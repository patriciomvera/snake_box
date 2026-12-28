import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x13783e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21a433849) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x102dfe260)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219422825) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11d88a)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021e43b869) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf5de4258)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1b43584d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdc5b124a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b859)) (.fork (leaf 0xe619431843) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb5d64234)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee5d5254)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2582b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd55a3246)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xee19c1b827)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba15422815) (leaf 0x10960b264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1a433847) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10a139) (leaf 0xc658523e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x79072)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1bc3384f) (leaf 0x148689288))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe0dba372)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0xea1cc32835) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea39471865)) (.fork (leaf 0xe21a432849) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd1d9c244)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x151872))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x105603262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x87)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12e82c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x145683286))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdedb624c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda1ac32863)) (.fork (leaf 0x1422644b889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x110e1a268)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xe61ac31843) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb9d6c236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1dc39867) (leaf 0x14a864))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd8daa248)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133836)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x12620c09803)) (.fork (leaf 0x13623445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xffdf825e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61dc39833) (leaf 0x14585a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc037e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2d4568a5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13683c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21d439835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x129822)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21a433829) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba1540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x103153) (leaf 0x103e00260)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c460881)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf7de825a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3946686d)) (.fork (leaf 0xfa1b43282d) (leaf 0x143856))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1348b8)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 23 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646b859)) (.fork (leaf 0xd619c31823) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea1d432835) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12b8a6)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x124818)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac1782b)) (.fork (leaf 0x16626c49883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x10a60d264)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc7d8830e)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x640a813024043084)) (.fork (leaf 0x15226444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfedf625e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f63cc71873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3545a895)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114e2226a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xce19431823) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d432855) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12a8a4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d21a432849) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x123816)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1a224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x106e06262)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc4581300)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x5b036)) (.fork (leaf 0x14622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63d4798b3)) (.fork (leaf 0xde1ac3382f) (leaf 0x146685286))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb836e)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e440879)) (.fork (leaf 0x1722644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x111e1c268)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63746d85b)) (.fork (leaf 0xea1b434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf3de0258)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1b435865) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12589a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ce12422)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21a433865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1322240c809)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1308b0)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2ec568ab)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394668c5)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21d439865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe7dc8250)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21c434867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xced96242)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1035ff260)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbfd782ee)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43a839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12d8aa)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde19c27847)) (.fork (leaf 0x111195) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c64859)) (.fork (leaf 0xe61ac33863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb6d66234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1942a835) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeedd63aa)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4346)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x13625449883) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x109e0c264)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee19c31847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc758723e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x15224444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12f8ae)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x108a0f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12789e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x17a2d44e895)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11462126a)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe619c32863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21a432849) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd259d338)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba15429845) (leaf 0x105e04406)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc357f2fc)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x4f01e)) (.fork (leaf 0x20220438841) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc35867) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdf5b736c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11161b268)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ca1d432863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbbd702de)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3ec798db)) (.fork (leaf 0xee1cc33837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12c828)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b43584d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10c611266)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18620c21803)) (.fork (leaf 0x13623c45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1005f93f0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x3342e84f09c1362484501a)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x116e2626c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 77 [78, 79, 73, 69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021842e859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1d439835) (leaf 0x14785e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe95cb252)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239471865)) (.fork (leaf 0x1d21a433849) (leaf 0x140850))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd0d9a244)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x131832)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ca19422825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11e80c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0x102a03) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf8dea25a)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10616d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12681c)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x109159) (leaf 0x110619268)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646a899)) (.fork (leaf 0xe619c31843) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb8d6a236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21dc39837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf0dda256)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1622bc1882f)) (.fork (leaf 0x13a2644a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ae0e264)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x120810)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1922a444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xff5f725e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61d439853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe35bf24e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11562326a)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd619431843) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a875)) (.fork (leaf 0xf21d42a835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xed5d3254)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea394628a5)) (.fork (leaf 0xde1b43584b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd45a1246)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1941a825)) (.fork (leaf 0x1a228448889) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1328b4)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xd219c31847) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x102139) (leaf 0x11f80e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6a054)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfc5f13e0)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xde1ac2782f) (leaf 0x144858))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b9370)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xda1a432825) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbdd742e6)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf4de2258)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239464869)) (.fork (leaf 0xda1ac3282d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb024a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10d613424)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219c32829) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121892)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19222424809)) (.fork (leaf 0x15a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1025fd260)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec5b8b3)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c63897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1378be))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba354668c5)) (leaf 0x17a2844e895))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe75c738c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202384688a1)) (.fork (leaf 0xe21a433829) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x102dfe3fa)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ca1a432825) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbf57723a)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1021e43b839) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1942a845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe619431823) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6565234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d42a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee5d53a8)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca31452865)) (.fork (leaf 0xde1ac3182b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x12e25449883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10960b414)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1a433827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc6d8623e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x13224444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12f82e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0xde19c2782f) (leaf 0x148689510))) (.fork (.fork (leaf 0x102145) (leaf 0x12781e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3345688d)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd619c32863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ea1d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xeadce252)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d21c434865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2444788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x105e04262)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc357f23c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfadee25c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023c4688b1)) (.fork (leaf 0xe21bc3582f) (leaf 0x145683504))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b724c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde1ac33863)) (.fork (leaf 0x1722644b889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x110e1a432)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe61ac31823) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba56d236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf25dd256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xe21b435865) (leaf 0x142854))) (.fork (.fork (leaf 0x10a13f) (leaf 0xd95ab248)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa2744a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1338b6)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba3546685d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xca58d240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14620c11803)) (.fork (leaf 0x19623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10c151) (leaf 0xffdf83ee)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61cc31853) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c124e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10aa13) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1d439855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1298a2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d21e434867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x122894)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x108153) (leaf 0x103e003fe)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ca1b432825) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc157b2f4)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf85e925a)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x144681286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1c61ac33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8569236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x112a23)) (.fork (leaf 0xf21dc39867) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13e675282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124898)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d418)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc8589310)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfedf63ea)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b897)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e22442)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf21d432835) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xecdd2254)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d21a432829) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x123896)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x107607262)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc4d82302)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6704e)) (.fork (leaf 0x18622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf03de)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1bc3584f) (leaf 0x146685508))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x111e1c436)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1a432845) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbd5732e4)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x110a1f)) (.fork (leaf 0xfe1dc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf45e1258)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a472869)) (.fork (leaf 0xda1ac3284d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdb5af24a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10d613266)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd219c32849) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121812)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15222414809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x101dfc260)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c63897)) (.fork (leaf 0xfe17c2781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3946a8c5)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21d439855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe7dc838e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433849) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0x101153) (leaf 0x1035ff3fc)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda19422825) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc05792f0)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e434839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf75e725a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da1b43584d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x134838)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b899)) (.fork (leaf 0xd619c31843) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x11b806)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12b826)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd65a5348)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16625449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x109e0c416)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xce18c23827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc758730c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x19224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfe5f525e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1021c436851) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe25bd24e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ba3544e895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114621440)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xce19431843) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12a824)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1422741081d)) (.fork (leaf 0x16224446889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106605262)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc3d802fe)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x5702e)) (.fork (leaf 0x12622c41803) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0xde1ac3384f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdfdb824c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ca19431825) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbc5712e0)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12c8a8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a472869)) (.fork (leaf 0xe21b43582d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12581a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21a433865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcb58f240)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12222408809)) (.fork (leaf 0x19623c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x130830)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc29833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1622bc568ab)) (leaf 0x11219b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 12 1 2 (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021842c821) (leaf 0x138840))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xea1cc32855) (leaf 0x1478de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe9dcc252)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da39471865)) (.fork (leaf 0x1d21a433829) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd159b244)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1318b2)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11e88c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3345686d)) (.fork (leaf 0xe21bc35867) (leaf 0x144e82502))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12689c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd219c32863)) (.fork (leaf 0x13225c4a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110619430)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xe619c31823) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xf21dc33837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf15db256)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1ba3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x120890)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x11620c05803)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xff5f73ec)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c5d89b)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x115623444)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a859)) (.fork (leaf 0xd619431823) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeddd4254)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea39462865)) (.fork (leaf 0xde1b43582b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x108e0a264)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x13065927a))) (.fork (.fork (leaf 0x108139) (leaf 0x11f88e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0x18624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfcdf225c)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe0dba24c)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ca1b434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f4768bd)) (.fork (leaf 0x106a0b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239454869)) (.fork (leaf 0x1da1b435865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdbdb035e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d21a433865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcd593242)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd3f8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x118e2a26c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62a263c7d30fba065218ec31d12b513163f7895c8987143c20d8502896f08d411d8049093b09140c8448b90ae27bc42c4489895a2724253405d80ba256a243c6190c3625b2242c95712b60fac26e83710692070403480470321120e3d0818c89031e8442944678bca214a1eacd9d1b3e0f54487895c88cb20ac412819488c30d344ad445f96fa2e4a226cbc704922f2208cc11912a9112e212844989ae1292222c7f712b90ea620d83a88887109426c84a4887f1dbc0ca85c9101510ee345865b0c5619ca0b7c959029205bc3754437894a2744254417189ae05c221acd87038e3622207c11b12a910164aa898d0229027e04f895487fb32bc66243fb9a32070c68d43e59b520f921f9c9cb09fd0fb620d84fa87d7256c26e834c87a70f4c6d943e587a636c21f0c41507c109ee13d89b104ed05de0bb81790f810b7e16f895e82e3104c25241578ce2055c337416f82de0564336415d82e2057433643e192c214d41d4437192ae13741b843db9aa611fc6aa43d59b3a149c6cf43d39b5a07246d74149827a052433643cf8bca183a1e6c20104ed0426084815903290f2e1e4862d0c6606340ca87a10ede1f0a1e4c66f13ee19b21dbc4551386115a1d4c96103de0ea21ccc9530e6e0e621cac8cf072a257a19ac33512b90ea628884fe87431b142f285aa82a305444af409f813e17344ac439f8ee61f0a1ccc95310d617ac3074395882612aa1c3c95f08a21164025847b03210e162c5868f0ced0dce0d686b90c5a18a21b8c1c512ad0d564978905119a25021a2c207035209da19dc87b10fa25b2199c81906650cde1bf838103150cd60c087f3066720740ca433192b208fc4d0823a830325743f781810fe50cae1bc837503150ca61be837b03150c9e0d383a9073201f2191cdcf1bbd09a61348c28861f09a4613430d84d23092185c26918450c0e1348c20841b08345a042ff841a2cfa178c20d16790b9e1068b3a85c7083459c416d82da2cca170c16d16610b5e0b68b2e859705b459642c782da2caa113c22716290b161138b128587089c58842c1844e2c3a15fc22716190af612e8ab28577097455842b784ba2aba15ac25d15590ab60598a90846f08dc540429d846e29fa125c24b14e5097e1258a708443298c12f822114a90a1e12f8a5084eb24342de86da84e70c24257426f8d1618cc33a426d822a2552134cc1d035e307a133c6ef0de21bcc37a819504c31f543ec896c84b707044ab422f8cea277c339422d95122a2c04bc5bf012e2572113cb09035a2c2a0b6cb27165205ae0b5864302da25620b5c16b12ad084658b899b1631083e5a18b450347068c3308956841b2cd40da8b3683a30744101cae515e507461308107820e097455a8229154e096c54b8237150e083c1068211044e08b410181d11bba376c50b41d183a22892101c203146508b61168a3c844f089c52542118422296a106c20d14d5083e1178a78820f097411480b3046e092c5648acb156e2ae45598aa3154a2a645498a8114e6041c110820f14a629545278a4301722902083ca6314ba041c4aa426195be2b3212fc25f147e067c520425f841e290a12ecaa903662aaa114c0b304b62a52059c25d04be08a4110820f14ca299c52f8a5314aa293c52180b31481097e1258a7484bb08dc541425b84b6092c1178a7684b708dc542424b94da06c4537423794f6069c53e422f841a08a4534420d8422083452c4211844e08445244227845a089c51d422d845a08bc6ed8dd9142908be0e88a22845b080c5184229841a088452b420d842208345234211844e084451c4227844e08a46ec8dd7142508a60e88a20844f080c5174221841a083c522420d8422083451b4211842208846eb8dd5142108860e88a1e8423080c516420f841a28d410782111ba63744506421183a2286a107c20314510836106820f1baa374c507420f83a22872106ca2b0407253c51341d1929628620e7c00913ba002a0e5c00913b6002a0e4c00913b2002a0e3c00913ae002a0e1c009139a002a0dcc009137a002a0dbc00512fa001a0dac00512f6001a0d9c00512f2001a0d8c00512ee001a0d7c00112ea000a0d6c00112e6000a0d3c00112e2000a0cfc00112de000a0cac951129a25a20c8c94f1296259a0c6c94d12a225920c5c94b129e258a0c3c93f001506063cb800682f71e5400341798f1e001a0bbc78d000d05ce3b1800282e31954003416f8ca6001a0aec651000d0566327800682af193400341498c8e001a09ec645000d04de3128002826b1884001410b8bbe001a084c5dd000d04062eb800681fb174400340db8b3e001a067c59d000d032e2cd8006818f166400340b98ae2000a059c56f000502ae003856d00090256003856b000901ee0038569000901e60038567000901de0038565000901c60038563000901be2a0800880db0bfc002406985e20012031c2c700010186162800080bf0b0c0004059857e000202ac2b7001101360c3800480970604002404982f20012023c1770009010609b8000807702cc00240398156001201bc07b000100d60388000806301b4002402f80d20012014c061000900960028025000d008e0028023000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2da2186cb5516d10c0e181865319290c0e16b85a718fd0b5e2a282d7061a0c0c61945458a8a31aa16bc75f05ae1a0c5fc475f8eba19fe33f8be28ebb1d4c33ec67d179d1d4e3a7867b8cf62ee23a7c74f0cf319e45d1474f8e9a19ae3358b948e9b1d2c171c2e316fd1d2e3a382c7858e2daa3a3c747041f083c5ab45678e8a072c43788cd1232250211bc237050f2ba4143856715f91d1e11b8565857e1594575473f886a0f5239ec6a30d511cee6a88d628e6b35446b0472d9a9e3582394cd2f1a811c7e6978d3e8e3b33f432b471799b233ba388ccdb19d91c3e66c8cec8e1b32bc66347099916328237ec57118e909a65f682688def2fbc13446eb978a2f62373cbc317b11b7e5e28bda8db72e6c5d641d183a22e2a36ac1d1171108de3668237157d1b3655d8ad4864736dc19146c79b6a0c8a35dcdb71b751ae66da8dba8497092c5b9457784962dc20e8c24b03a22dd2165c2cb16b1092e35c857d05fe0b842bb824b16451ae61658b5c8d6b0b2c5ad43239b720c8a1e9cdab07a50f566cd83d48d5336641ea45dd9b2e1772353cd950bb910d66b884348d4735bc21a46699ada19a2350cd6b0cd119866b486608cb3359c33046579a1619622b4cd090cad0fee68383fb0ad2344a1fdc3fb1a3d194e63d85a78a8a319a2b8cc390ca515b661b8570861f30d4187456b98620c322a2c3030ad615b46178545187d15b62b68c4c8ad715ac62d426997fe09a2185cbfd06150b9e5fd82e68adf2fdc16b43038d060c0c2b78bf50b4e30122b7c56f18251a0e5ef867f979619f65da867b973e19e65c8866b96f60b8e5b382c7841e2d4a15fcafb050d083e2b3820f05c60b1c58d8af9057d083e1078b468acf2b9c2b2cabb15a108b6527822c8ac7293411643238646158c2b28dc48ac7158c6e643238646159c2b28dc28acf158c6e54435886a36142b38d7a886b10d46c746698cd2360c2b38d788cd310d46c646618cc236042b38d768cc310d46c546598cb215a468b465987f6348a32bc6570ad2345232bc3fb1a41195632a85691a2119561fd8d1c8ca7194c32a8545188d19562b68c548ca715ac63145718ae2194c2a28c448ca715b462945718ad63182187c30f0ae2151462145718ada3142187c56b18bd0c36186830f0a8a3102187c56d189d0c362b58c5c84d309a418685a718190c362b78c1a86170c3c18585a718150c2e2b78c1885cf0c3417385a718110b9e2b78c1685af0c2c16b85a7180d0b5e2b78c1485970a74178857705832c7c16b429d841e2d2a143c28705ce0b2c1608b1c850f083c5a4422d856a1504116825f853a097c14385708ca335f426f8d7e89ab2554204895a887f05cc21f44b7896e25620b1c1a7013a135209dc1ad033a058c09d464f8516053c10d45138d1e144a0cdc1ad0336059409d43a1834e0e82202c405023119361db895e8c9713fc4b0464789f22582322c6eb12b1190e37389588c771ba44ac41b983721d82307c60f12a5183630689528c2318444a946398fea257231bc7f112b918d60d782c88c631fcc4ae462f88a2257a314c1ad02750ebe1d7895c8c4f06d432c4625834e01f222cc45912bd115622a895e88a7114c4af462188ae257a0c4c1b50311187e0d68628847308e44ac423b8476256211ec23d12b10d4e1a9895a86930d244ad461b91de258230cc8f512c10446088895489f713ec4b04613834e16aa2c7c691118619ca2bbc2c30b1e2b34580895515ca2ba456985770c172adc06f8ab88c1307a4303c2a30505119666e846519bd181618a831b0315180e4ab819d02c6096a2ffc851141221522fccb770d262de22f9c41f0315154e0e78552822f045c4aa45df905a20bc4b645718ae229821eac3d51b4517761ea8da0845b08b454645418a822a722ecc14d009a086a1afcc8d06be323a2ebcbc70dee2f222e8ccdd103e337a2e0cbc70dfa2f222dfc86b0902214c3d1818c8b5b0c7418b88528b4f300c1548c008b4b2f545eb8bc717922eec4dd8bb289bf137c4ad45a39036205c4b645a1832e0a2c13f42a9855225522cfc209040e062a2cdc19704f115e61e0881f12b9157e1a7895a8ab732341b78c8e83a3166c2ce820d02da092c59282270abe156c0e880b3045209745828b07159a03ec55c8af7151617e44a940fb95222a942bc8ab715ea2a6407d89548af32acc5508ab1158e2b6c5728aee8ab7156c56085788abf2b342af8adb15e20744583459d841e2d3a2cdcb6116be166c108c21116a1166e125859996420b8417f857d841e2d32125c2c50b3215f4578824b0abe2b722cccb030b1f15f42c0cae515d915f6125857995ae2b322bbc2371579092e11b855b158508de15b85730aee088611b824b0ae208822bbc22d151d15ce2a08a9e8ae3255452e805d14bd15be60781b9182115b662481b7189515ae62b831d18b115a6687887f1a19159e4af8d73097e35d21eac95f07aa367c2858d9c87ab0f544b045659b7e072c6e045639b8e073c6e4455f8ab60af656382bd0a8208a4551455b8576153411682ac8a9b1504550422d845a254a2a2c95b187a0bb461d4235846a25622a0ca99013e2a6a29bcaf515ee145e30b86150329144e2c386768a1b16dc36d427389ae09ca285c51312bd13ae309895289cf07f40d482a304ed13560f6807c899f114c264c47b08fa0642218c4330862) (ReplayFast.packedGroup 6 0x6dc0ca423592b20a8c11d8049046926363a48670930705ac43a497d813612da4bdc06100c625e63c6895a92ef22ec1a44975848e09044b5423992b2090c0b0823886a7256c1a989850abd25ce64684c7191d25c631986f10d16189a4b7c95b09c6016c1a447b38f661ea244ccbf30e922fc2125c899049625a64b38b6c8497092c5c2496796ee2de45b289ad16c525962dc833492c70a2c06e81970c11032e065819492a325841948794928710943e043a98752258249fc5b30c2510862cf84210c51232e5e3825317911bae13c899504fd1b7e37586df178e2f245df8bb313762ec2308c2771195040630881010c1d24f60a3819a913b2274394430f913a1c7a173c2e7061d22661258b868e532264394475d913234f22b8c75d0adb338467b44798ada11e42b88c76927715b463949258ada31c23aec75d1135227e67d889e924324a429e8958923f037c4aa47498e92254a48dc31306ea20f231bc63712b9246635a85a6874316cc2e583a0922f255404d8116922b24e44574913921a1862488c5eb121f1d54360878a921733e444f4285851e0a144b546f58c7a1bd2211c2011061014e48686b300a5108621084230315242620183d6920f219442a490581aa03640c5487990f21c7a480c36906da25aa1e3c3c70ba2257247dc955022e261420748f999ca23be44d8cf50eb9239e43085ac896f008c00d8959054612da412c68f10490f1e66e83c719bd239657b8af5024e25521b6cc8d06da323a1b4cc8f191a0da44ad436d86da256a452c7771149120e3d184829167255c0d088b291a718544a948d192b2172438288cf8c7627d432148cb8bda254a464c47d02c211b2463c5e50b621ac446048c5842a00ec10d48ad92b22ec42eb8bbb17a122262c688888f7f1a8444c87be8bdb17b4456485190b227b44284867921a219a24ec243093923062e58612917f2f1c5e485c10e0e25b2416c4b9105916965eb85a517622eea45ec861110612040c648bb89aa17fa45cc5631002065245bc95310d6163430848b5913234ea459c4dd04b5121626c847080a7248c47c403192ae12144ad895700a61374230803106e122c63198194847b01440c8423992b208f44c68238915f17ac456c86b10a5121602d848491570aac12d439992a616341cc48a984da00e4088415b82b618a21f6c9610a1e0fb2445c511106121a64ae890d10d11cee3288d4d0e76222c3dc48a78ca21ee243cc8790e39229643f88790ca9198632886608cb3194432c475d90f20fea35ac7e10d6915ae23c856a861f11e4187422d8fc208b43ae8be68adb11e42b646fd88f21bf2125c7e104950b5e11687e108f20b5a3a6c7e1045a1d323a9c7e1045a1d4a181c22d0fc211e41818ca68a8b08b43f085448ebf1f84116875e914708b43f0875d17c1194e3f0822d0ca508de3f0822d046d1d3e3f0822d0e9e2ef2450c1d10db51cf6328873c8e7f194439f46698ca219a2350c6510d411ca643f87288e3f21fc38f489f90f215a244ec8790caf33fc32b489b90fe34aa44cc87f1a590b7e3c082df12b9225e0b38628912b25740c687730989224e0d481ab031522462268bd48c6f18dc5018630911f13740d284a490cf2194433488d903a03f4407488b9abe350c6a348898e8619ba3a5c22d0fc21d2c22f8653110f17e45b248838f461b5643088528aef0d7c6408c6518d90b2e64b8c9906be31943b241d18fc21b542bb8b6311020b2c0e845778aee0742440c1d316a121fe692842b1a4d1f8658b8151163111e623c87e112b921e66818d0110f2254a165c2cb04951e7e3cf895c90ef065c258c4d7096121d626b84688b1316244ac486992ba1e04433c5bd0989218e0d0885f854a09ea42ec4bf12bd20f616a883882f71f140bd87c290730bac31a4837819e031c306483586ca0642418c5350a0520be345863304de278c33b482d896625aa3e3c2a10f8d20963458194903f0f6c6ae48159a8e35620eecb7703ba2de22b1cbc70e022f2211bcacd046d08b62b18591045920265bb86a516f109d63a1827483a72ddc0e98b7888db11b44e28470900b1ae43634803973a2e92400cbc70e0a2f223fec29f054e11da3f9c1fd03fe062a3f8c1f103e6062a3f7ccb519791f8661582df185911e66158781185911de23c84768deb18ac30f46ef8dde1bd44b647dd99aa33a23eac3170f191f3615287c7834209da3e0c4d7095d0f3615183cc8f7f34ec3decd4b1ab91eee2bc81908f731cf435083d30d4e1ae41f286c688ef11dc4b547b78de606523d9c2a312a91ec632d865f03191ebe3e28a030f8d162637985c90c7513ae4a985890f8a1e2406789e509d51ea613b89a304f91e9e2c587c501b619c23cfc333032a1de431c4799832e1e5e25e84888f2b145427d479392a621c42c689530b7a1d0c307478f834212923c6c1a109ba12923c5c7370f0d1e2606780c70c211e1e32e872a8f07064c0c546658cca198c0c6477f8826257a04bc09712a517ce20e85f28e8b12ec209827286ab21a40e5874506a919866ab86608efb34d46a4477b9a6a351232acd291a0a19523bbcce119e51dd665c8cd28ee332e4666476f9926329a16bc2d718f91d966348c7c8adf31a4641456b8ade15aa3b1cbcd17c11d865e68be68e9b1d3c5db474797422eda341cba11779194e3a68b928b4f2d545b745458e8e))) (q (ReplayFast.packedGroup 6 0x326c386474d94161d342eb89e494cf246451c4a3d939a256a3d4c20901aa1ea24ddc95b18f20d7c51e43d390e226ea191c3d30645227e672889e8ac7158c29b4a6599ce227a521ca4312e5121e57b848715e9294626b895a9397065c4e5899514a11b1e1458a648d731ae43634a65920a181a531c8ad114d298611b830c94bf326c50e4a5d98ca296211ecb9d174a1a0c11e4a5b99ae33a252cc56f148b291463c876487cb35641f24a0b973a228e3a989e51412228a210c0170026108249ec41903e224f24d6c9ad08f126364c684788d77263437e43d387a61aea35cc3d30d711c36505870c948f282c6614a1d94163302125c24b141d26c65f589b0941b2e0c50645838b06254a503c91f143902ae05580948fcf12ec3f3491b882e246a4edc9db140d26e652389b88f7f33543df451792a6183404a851694af0144095826c94ab33a46648cd482c702240b148a3914626e2529c7550d5a1caa520cbd11405276e52089da91333324668422d845a2262528c28b03ea09fa4f0c1e913c1292e50a868294930a8c10087a8948f1d342268762900b1a8432c8804948b32645084a4194822f422eecaf702562bd21f2c73f0cb20f4c2ee86bb07ca0c8a521c1b5046929062eb8bb285af14dc16b4a3f8eba352a51ecc81146d08f6503823c94772fa44d84a399702283251bcc97142128d60fc81fb031528ce3788626946328545d34a2f83d2193a516ca150e8d28ae2ee83e486cb32341b28c8e85970b2c5084a29943206dc45c4a07974e281a513c1b70a6d281e5d888ad1776281a453cbe511311d7e3af89b88f7b1cb445a87bd114d0b5e16b83030ede28961af8c648d631d943b746af8d5e1ac40c6405584ee015413c4a23828e18a230fc6410c3d115622a895e94431a2c3198676943f03741e645878d1e161c3384a1d8bd60f344aa4a1b96c6255c2a28a1a900b1cfc2ee8804943717e450a42cb98f2256c6378c81059528665e389f51791285e0b081888b0717a42c1860e900b0f4c1f288048d4f1a9c1f2473b93ee1cea3a5c9f313ba1d2a453c9f7114d1dbe651876e845b27744f9822c8e1b328c38643fd99460ff216bc9dd13e60b5a3a6c9dd13e61d323a9c9dd13e61d4a2a2c9dd0a891d7e4ee89f30ebd228e4ee89f31145194e4ee89f30ca508de4ee8236942b27cc22f474f93e627743a748a193e622820e8c9f303a2284e5cd8bae87a727dc1e943e593ee0f92508cca31955283e4f98b98941b27cc5cb4a0b994632b23dbc6f10f6d0c0e4f98ca313ba31e41814a09889a2ec2503cbd3173a1d1a502c60502e1280e3b0889893f7244c4b049f79b4a24846d345a5978216924fac25704a60642432c95d10ca18c24f9cb8d03ee2e3a448c95917662efc44849ed92c20ddc1f647d3991a1f4c647445588b2267422a47bf99d21efa4f3c8b51a951e0e0cc878293cb1d8c4dc49e1854603743d4413b828e04ea4efc31d12f127464e889dd956e2ae448f49db974e2eec11e49d9924a32123dfc90b0f7d275e0a6821693a32b9411b49cd88361e624e5c28b03ea166a4e3c95f03220b6c1c349c3913226f65e88be490cf219c4ae49bb92ba16f449f489991320b9a4dcc8990ad526c644c830a935b226437b498d913209a216bc89905ad0c0e44c830292cb248c359861a927f257448684c4920f104c401c4bd09551f9e42e858d02f51ebe4a988710b1a183a3a0c31709ba10da2ecc95f029a11f431044b797aa16942eb880288772ddc3558b78847b11345e84235991a323c2ad8834845f250c4d2844a830f19dc4f1867482ef26a44bd895709de13b427b801700220cdc1bd805900be018403181af12a6256c4d68177073206bc031806100be016400b8011066e0dec27b84ed09de25ec4ab89a912a6256c4d68177030e26a41bd801700220cdc0d7806300c2017c02c84f709da13bc4bd895712a6256c4d681770b1a2574430890d11ae237c46d88fd120623844aa843b0bca0e8449f89071176183c04f887d10f6267c3a48741046a12dc4b686eb1186068c11781510c5e114c24f8353069201b411e443b92be254c2c6895b12ba21843d889b10dea26cc0a8862f08a621743f389770e9219c4306899f1119061e4a9858d12ba21840c381a30f6217942ec860e830f2574430895303022594318881b102e13142c6843b02a2163c1178677030e1eac3a0833b12da24d4428443b92a618bc229843b12a917664aa87490dd510ee4ae8861030225942c6885d0ce21d0c3a4821b12be176446284b3097218c440e895b0fce1bac21d849f06a601b40c8805106ce0dbc1a487af080e1e8c4ba8895074225624bbc1b312b61bac10d85d9093e23441a982a300da09f40c8891f00a225da3f3c09510ba1e7c41281b10ce21d242fdc6eb118a176424f819100da0d4a04ac079012a1e7a0bbc58d12ba218404b85b30b7a16e43d885fb11ae237c46d88fd120623843f389b113660544317898d10ba267c0bb88248bf725742de80970b1a21844dc895d0b7a025c2c68861103620644b2898d02a208bc2c78677030e1d042fd833b0b4624d448349b9888a1de44b2898d02a208bc4dac85d128505de0bb88129367260c30f49b1831a17a445e498d8c5e085442e898c935b256c030819708952596345895d0d1e259441249a992b6268e3a2895e933f1a34348833a9337) (q (ReplayFast.packedGroup 6 0x335438b4ba399aa33aa0e8c1d10dcd2e860e886de8e7b364439e46a79b221a9a5cfcd930e79198e6c986a68ab7156c4b04037806e256211bc2370cc512c620984b09437106450d4a85971e08b2477c1f515090cc65cc8a36806f027401b83308e7734cc6c98cbf19ae33a448588b50e7634dc477889919c92e5616f8452971f202421d8b9496832d04523461795ee185c57a4b7d976225641658a3716fa1d3403d8b8e973700940118b46973301c403b8972972f006c00e8b46972b266c0ee4b9198ca29742b78a46971f239452147bd9216364c3de4423882a108a3fcc90d0ff12d9e5d98b6712b114363db850c88470ddc28784228a1b14340ca4b8d863a22ba5bfc85d09112df651b82cb0fa62dfa018c95b062e00c23a5cc6d16f9198e51886630e952d9e5188b66970706d45a34b8191ca2d1a5bfc5370e992df658d8b4296f700a401784049537257c2648a9a96d7297c2bb8a1c96cf2eec22689c296af14c4295896a937726ec52e4b2b89ae2caa5aac5d9138d2c46009800f03262c42306cb2d173a12da118c2310466044207ec60d01fa233a5a9c95311a616dc3064b4f90ba29ca5a6c5c9119d2d2e467809f0ea52d2618b87c0968f08d44ad4b4596821c324ebc24313ad2d0e50e8b4198f23202363c1970d8d0e7e241839f03192a6e4af841308a9246648c8a39141a259c57e403192aa100c4aa895b12ae2a6c0184b3f9496270c4538b31889a2cc259ec4d7134122ce4ab82a511652cee24188ae96730ca459a45df8bbe209259bc9d111212cd629a81ef16312cce57e8a2c96632ec45164a678b1a21ac3e24a6192b22ecc2268bbb14d508de11b8a39141a259c530498d96a217e453348a19142263250ecc9d1439291e64e8a468e1b32743864b2f92761c2258dc93b190d2c2e492870893632f4c4d848a797a6229a125c24b175127461258baa83a3092c0e8474b8e962e9a48cc9d112311ad64e886b4846f08dc48c40cb8196254a357c6af1635244649c891086e7196c1b9441f883e06a40a04ad19616258250dc1eb15a1194e20a865282c7035c0b1498d8dbe286c4c64b2d92b22ec42eb8aee9657104c23d4b2989ae29ba0b1c37902c52c9e42e8a9c8ea7004c3a946618cc228aa590c67102a221743174b1f92a616340804b1d923e17ac13b4b1b831a18b430f4b198a2a2c5e21285029157255c02d84e311552c5639f86b89627254c2db8398962317cc3cb4b0f880603741bb83d686e719041b948b392ae016c459453b8546135c203853b0aa52c364ab8b630bf22bea50dc4b71475200e401867088cf21ac233474794361d1a551caa30f7511ee174847b13412c2e28884150c951c263848c7919092c2626e8aae95fb274418648ab92ae05a44554afb96da28e257cc41508452bce0a8819a89630c242584aef977e2f52576c5dd145125c631f897095d725f44ac496f92b60bac4b74ab192ae180c5584ae789ae0c5c2524a2792ae016c4ab816509c6096a3f7c5d10fdd223e66e83bd19bd0e7e438839e896312ec25841418282056a331c8e51012289c0ee41578cc62a72065c86b0b1a1cc445b8399020216c406587a1090205ec275872702ad032e435858d0e62223c33286330c5a19c424180ca90cb206c4324ad59242248c3254ad1828e225a565c1a30949187e3d8861e959332f45218a36958f06843a04abb82a2053c1e44ab592be105423b8620956318143c64a338c6628ca018c03112b52abe30284a48107020c04c8624955b0c5c1174aab8a6a1054464488f8cca19ba445c31b111d1b1e0f486c68ca707bc445422d8ca608b21b2c36512b51d4e0fd87528c8f0c5c53d41f9885e07e21e9c3d312b91086007842087e725841f98646919f233c4ac4aa9883e04ea3ddc7bb19b9269625289a5095d2a9e2e88cb50ee12a8e0da84649543224c2524a95863a2a5254fc7490e6e09f24d0c473134211ba3ddccdf078e1eea54ec62d11112a6e4aa840300b622a2540c413062e2a0254cc2a30fe609da54bc59f120a1f3254ac85d094d2a4e26a840310a120a6302844a90432084414896c94431d0c51045638e9a158c4f24a878ba232d253bca77032119863bd8660845b08b44534a6d832213245364a7f99ce23ba401c10110491f3e457831d12b61374401460392ae137402d860284cf29fc3e78266896f2e944488bc1096d285e264874f8322127450b422d93a21ad45b68a39174e1d3c4ed822c950b2584288841509f52a0e26c839494e7104c26c84ac94070c744a1895a8ea7003419480890c4907765bb8b790bf2255c0ee8a72845b274435a8b6d14720c3450a823d173a1d4c1168a0914052a0625e887694ff1bbc3e88266831f1ebc0c788e714fb17ac4a94a7789920ba4239495192a621c42c6860c8f5f257c209878c8b6716cc3d7415782ae06522adca3512a1063e49c8961084a13740c7885d034212b20c7c7270e2a29dc3c6895f031e29ec4198309063a27bc2dc4365946e0b2c1b2855b143227920c7c18f0f2d180e155860294f70c74430848a94ef29dc53cc93912c129de21287d48b73254c3d7858d116e16e40ab8671019705ec065413b83d604ea53aca6f0ce129ce0ec81909007063c40148159a860f6c40a4a7192a616f41cc4a6f90ba12ba536c15f090907e60ce81f902ca288a535cbd11361299e4e88a6694d3) (ReplayFast.packedGroup 6 0x82e18b838106fe2a820bbc74512b500de3c18796806b2574165895f07b6255c2fc8cb31a66256c5ce8b15174a1ad412584b716c6254c4aa8ae50ba200dc4888bdd1396228451d8b5115fa2cfc59783fd13523194636874b0e2208e467888791aca15c44a9895712ba0b2c4ad895f006e255448889cb135208e46b28d3319662b3435a8b9d04962c5425b8bdd147622845d285f916c62d4457e8b3f165e0ff42e88c650e961c44678887918da07d4572851107b6194c50d8177199224143ee83cd1216224c5da803513ae31e464084a1197a334447c820a8ae32ec42b18a5d197a296c4858bb51992334447c8d37177235744028d590efa22943b882d798f20b5a250c74714b908e66598acd0d6a2e741258b15096e254c4ab895b059600dc4888bdd147622845d285f916c625544e58b5115fa2cfc59783fd12ba257c2e889a918ca1d2c3888c6d15ca0f6c6998cc90fba0c3c63c8c81047203745ec8a1e84732ec45be8563197a0b5c6688d650ee2227c2b88bb5041734dc5dc8d5d02532054402403792a6257c4aa85110826135c4ac81ef0ca614d40bb8aeb0a760a8c50d8905006e0c5c1c08aa0806f04a418e831b0c0a00dc04e824111f6245413e828f041619842508a98825325644aa82a303de194c0bb8a1b120a14ec29a8aeb082608e426b8aa1095e00dc04e84b90966090412388fb12d604a453b466192be2ad4310812909910d9635a8b9d04962c5425b8ba116c62bf45d28a4b17de26b458583fd0e1e21e43968c7913b2256c59f89c30ac60d9416b87dd197a1dd43b8890b11f222944f38d370efa1d746ae866085972b3435a8b9d04962c5425b895313c2255c165891117ba28ec450895b12be2574678841307b617e46598ba516c62b944d48c6516160ff46b2879916a22bf459f8c6d0e9631e46408bbf197a297451b88d311450b2e6598acd0d6a2e741258b15096e2e844ab85f916c6254c4ad895f13c22fd45a88afd174a292c5f789ad1352319458583fd12ba34cc4aa8ae51aca24445ee8b3f18da1d2c2e8871118f2320466487dd061e1cfc4ae85d1173a1ad41258b15096e255c2fc8b6312a6256c4af89e117ea2d4457e8ba514962fbc65989a918ca24445ee8b3f0e962e844d68b0b07fa359466487dd059632f46688a268e7f2ec45be856305ae32f43ba873e93c325644ad895f12ba278467886b5173a092c58a84b717422e9453089ad17662eec226841307b632cc699874518ca2c2c1fe8d650f32285c520874b0ba21c446a18bec93c325744ac895f12b617446648b2b062e2b3435a8b9d04962c5425b8ba1174a29844d68bb31776113420984d712ae17e46598b6312a625545728a8103d203741518b51142e2a7c5208b2f07fa163453785b315761d14632865f0e9631b433887dd0d2635945138cd1197a29744f0875e93cb25642268bb312b62e744f289550d8e285a3a3ca371702228a181c955024e245a165cbdd18f231945728955159a254c4b1874716a22cfc63682cb19022f1445142d7973a2b344a986b106061f4c0da88cb05ad0d9663683648cbf163432f8be28b67254c2f285b286cb31e4640836497eb104c26b831713491b1e5888799083a1b1a5c1c1e905461682599cd430f790f861f0896090cb23f44324303973a1ac45cd8b97168e286418149c394be2dac5cd8b971432270a50bcb631666255a4f0c8e50bba285a3a3cafd12aa27845a84365973a2b344a98a3706ca1f4c3a3853711ca2e0a181c8e506052f1651b8aed95ee2bd44728615148529ae52f8bc48ac72e745668afd145a158c4a948d395ee2bd447288d3148526c65ce8acd162a2e945dd86b5049612dc4a98a6b13622bb43a34bef94d62cc44d84b3396a217e45994bed94aa2f0a50dc1a914352f3e142829f04f91cfe44f873e95db185c576473f979e1cfa513cd33144d2f66273865303560cda5dfcd3312be33242e8870f0fba334443c890b11f22efa2b1c56300f22f625f1c65b073d15164af84130a4a2bf42a28b5111ca177425e8b5497bf177430b8aa294cb34cc65a8d4314c91cfe699895f1a6e2ee440f86a10d4e1cfa5edc717196a2f045e18cbd0fba28dc5cb8aa294cb33245324a278e22289a5eccb9d13ca2bb44514a27861e227c5134bc199921c5c6688bad17852c5635a8b0c92cb25944b04a279a86257c69983db17811efe1528a26871f11940d88cdd078e0e3c267466990f232f43968a370e7a2e5c5cc832315461efa1f2c9e71aba1a8438888f910f234dc39a8d4707c91986334866116292b2666e83c715910d16152834503421f34104882897af1f7465e890b19a22f5a51fcb9f11f228fa5ebc8f917992f3e3b88570947f28fc5e74bcd9a662f323bdccc90ef5299638b8771061e29945e04bd5862a20f2564c74b18da1c5c64088790e5a2e7c35c86630d4235744f3890b0fba2e8c66f8cd110562b225e6cd3717991ef638787dd10f21ef25e7cd5d179e1ae25dfcd370e6a2ebc40f873d177d2f3e35086628f7f1efc3534bcd9a66257c5d7881f0d42198c39fc6b90e7e2f2e1ed8bb48ef71c5c668887917461cb4485873d13ce0c8c6ae877a978b1f745e1c87912162f0639689e70e7a35745dfc6b90ef71a84353457199ca15c23aec77b1ab51cd63ae873497731d746a64bb5916a1cd25d7c8b51a992eb666b8cea8e2f)))) (q (q (ReplayFast.packedGroup 6 0x20da2dbc9530b1a119c43584810f62122442e87e7100516c64e6895e80df15144ac895d006a254c4af83ed08360dec1be8893118e01bc51e8a950906196c54e406f996a2ec456686b5006a25642eb81d118ca12c45ee86bb12a6108c4af895512ba0fb40848b1513a2183451d8b0b07fa0dec1be88930dd61d245b1841b07e6143c6998ae50a8a21ac67885ed0c2201541538c791aca27342448b5110ba12e43f3858d0bf22bf41e487c31462054431982df14c614dc2298c6d0e961d340378a5d07b2240441688790d62223c39d45458962255c4a9842310d6151418e89550f9a247c429454592ae068422544b192b200d44a984230bd61ccc2588a530cce231c59d44b192a6108c4ab81a1115e0c74221442392ba12c4211895e89630c5c01a84b10a8a254c4ac86b310d6248c556895f0836135c2b140fd92b2254c2db86f301f9158e2c6874312b2231c5658a6f04de2a742c3848302f61edc5a681948a8b255c0d0895712aa03741528030896325744f6895e879f254c2d883ce89432b344a98a3713762bb44dc446391322eb21ecccc90e2d0d961b28a870f790d96632874b15921ef216bc05b0d4a0dc2147c90b0e2222743968a3e831f24141e6412f9a66257c1ed897314d500d6097895b006a063c0d0895f006a24f44ad822512a904be14782d712c224e44ad8953006a257c097433192b60354482860512dd0a3e4af8035127a25544ad828e85af00d44aa895d05ae257c4ad895303f21054445832917aa2a5c097c1a1025d0b5e4af8955006a10544ad81f905ae222c20a855b06522f5216bc939051f0684112424b84720cc45ed422589ba218c21b8315120904be26e84370e822e32096c8630342106c55480d51611042620d87cd13be17b201ac95f12b600d44aa8109143607a41f0895310d60b5c096891b02c6224a096c95b12be00d44aa810912a60f846648b9d159a1ad41258b15096e2d8c5728545174a255c2fc8a4b17de2e844d6844d09422cbc3a28c6518da2c6c5a286c716a20a3c29d84130a4a33c46a18b2b07b2089457b8af511ca1774097812d16aa0644416852f1191089622689570bf22e745b18acd12a60894181875e85af0a8c20984d7155e2c740b8800d002a03542d6893915310a3e50d865316720df40d588288213256c01a89530b1a257c292886b08c62b3435a8b9d04962c5425b8ba112b22b944aa8bb1136226b45b180350a8a257c1ed895b174a255c4a985f912222f7459f8b2f02120a3c0cb81a903562d442b18c6f16362d14258831701ba0cac48483df14ba2e446328cc91aca0d9416b44b192b22b944aa8bb113622b3435a8b9d04962c5425b8ba1135a2e944ab85f916c600d42a2895312222f7459f8b2f051e065c5a8856318de2c6c5a2895b1992350c0848cf107b1118e4b088ef03ea0df41bd8ad11126257c258841302e21224502831d10ba051c51187c308c62e521b2ccbf19a22eb41b243d992be0f6c6998d650e8a297411c428f9a860424147436594ca1744513428f92b22b944aa8bb113622b3435a8b9d04962c5425b8ba1135a2e944ab85f916c600d42a2895312222f7459f8b2f12be256c2588c6518da2c6c5a2841307b634cc6b2879915ce2d44678856314ba2e445e08364821325645728955176226c456686b5173a092c58a84b7174226b45d289570bf22d8c01a854512a624445ee8b3f165e256c4e58b510ac631bc58d8b45021207d44aa81ab03520ca44af841317aa241458c8d4317ba25645d88ae513962d442b18cc907b634cc6b2874518ca29745c88717051e0c5c67888790e5a168416b428f92be1d146b285310a56350c5ee895917622b944aa89cb16a2158c66481f508260f6c26b8d33095e12e4259828f18ca2ec416b428f997e33445d6830f0e5a16846788b0f07b22f3c5ab4109806a33244ac8ae512aa2ec44d88acd0d6a2e741258b15096e2e844d68ba512ae17e45b1854512a624445ee8b3f165e272c5a8856318de2c6c5a2895f12b612c45c8871703ea1bac147874914ba31946a184130a4a2b542c6886b07b634cc6b28ae702e21224678831d10ba21e43f38a670f862aec1e4872d05be114c0848b1d0ffa223c3ee890b13ce357440288151a6e23e46688365997e0b5a084c31d19e2254c4ac8957122225544e58b5117ba16342fc886b17622b944ad85ad10ae22dc307878911d604243f688cf196a1ffc66f83648b43350c699895f197e33445d6890b13ce357440288151a6e23e45538a7e8ae3224c3028436844b2f740f48b63159a27945058b51145e08942d044a18bf2292c59f8a4117ba28b4181c91117650b2e590818684cb0c0c52b819084732d04105c71717862f043f787dc806b257c01a8961083632cc4ae8d3312b62e7458a8ba50d6a092c25b8ba116c6255c4aa8ae50bf2135c1f0895917622eec4d889ad1352319458583fd11de33242e8870f1aca1e645a88a17041633c443c823912b600d44b0895f0836135c477820b19e22e741f08bb10f32285c6b2895912ba17446648cb30d6a092c58a84b717422b944aa89b1135a26a46328b0b07fa254c2c68871174a2eec1ed8d3312ae197439b85eb0732025c132831d11ce191c2dc8933126e21ec46188bf14821d2c599426583ea135c20d851114de05c455d8265042908e65ee8563114e31bc52e874b17ad) (q (ReplayFast.packedGroup 6 0x19a43bd405393b232d4636874b00a5025e4ec8a5f07b2082c5e18a370fba32041e38a8518d9020e48f87b280a73204125403792b600d4041809700a627bc4af80cf12720fb41bd837d083600dc065889316fd033e3c9895c812f020c0298939006a257c4f6895d0f2629f4041c03512a6020c08080970b1a257c067841b0c66254c2c6874312b6122442e83c912ae04b44aa410192b600d4085814900a624d4497895f0836020c46d8101034606840d481ab12ae04a42878329106104064a9886b0b1a1d0c1e7841b140e122442e8955079a035455883c90c5a120c080412992a621ac4ae83d306ca16f43bc86910d1a177c31b41018fce0402085c083012f2e0c4aa408380a6052401a89530106256c47188eb068a1d0c2c6863312be106c4aa8097019f068c0d08a2112ad025e244885d02de0f2433682a905ae255a041c95b12a6257c041831d00a6106c01a8959029223a43c6895706e6231c241408392b62f74632803512b2175c35a8bb103a21aec0c78b51123227445968a3b1616254c3a1895f08362554029814911c623ac4358097034606840d481ab12ae2d8c06c85f915fa28c45318c6d16362d1466480cf03621a3c3d3838506ca21740a8850f065218bc32682d51126241404184c8819f25cc699886b083611940ca83db0e1e057465a8a5f0fba0c3c63c8c81146e32f4668889f176a21ac3f38d65169233c46998c79190228dc65e8cd111f234dc5dc881f0251025e0a48053126a24bc01a895312b2231c435818f0b1a1d0c4af841b12aa238c47488eb11b6122442e87e714ce1f0c13382df0216143c080891f0bd2210c58e87cd0552255c2c486450d5e0f24412839f032a05ac0b981510fb220dc06781711026108404b81b90636208419483ae82030404147436592a616343a1841b10d21444165428f89d606520c7c95f1479042e4a9874312ba16f44a882750c6e20dc08588b082bb16f41998398829300d44a983450e8616340a4886b079e257c20d815d07da0df41bd8893140e2c7c4ad848910ba25540c781ad0c06120c1e484eb0fce22c20aec95f12a621ac0a48bdd18ca2b3435a834516a224644e88ba10d76163401a874300a6257465985bd0f2634cc6b2891f140e213c4aa8ae50f8e068c67882a312ae2d8c41785f915fa332451885d10156145c2d28537147608b45858c6d0e960ff438887dd10f2242c5e688f919a232f44ad8a5911f626e45d98233075105265ee8c65159a1ad41a28b51123227445d086bb12a6163401a874312b22ec45968a3b1616257c20d886b079e2b941b289ed07da143c6788cc906fa0dec4498d65029200d41a2895f08360d941f6837d06f6224c4aa895310d616343a183cf0b7a1e4c2c1891f0f9a255c1cf885d0845052665a83fd051e00d41a2895912be106c1b283ed06fa0dec449895512a621ac2c6874313be1f34152891f163e256c244885d0fce13ac0ca815d029225c416b8a32851f255c5b185f915fa08dc5318c6d0e96108c42e83c902a218cc31684830fce14dc3a68a5d197a118c66883db071e0a3a211c48912b50a3e6a1828e874310fc0c64365868a25644af8ae512aa00d44a9886b0b1a1d0c1e7841b17ba319456686b516a224644e88ba10d762cb451d8b0b1762014c4ae8cb30b7a1e4c1fe8d330b06359448f884f0f9a33c44ab8b63199217e41cf8afd0ba202ac3878a3110ba21e45318c6d0e961f744858bcd11f2334465e895b14b212243a681a3105e14da1a2c9cb12a9014e029895a821306845a740d992b2172437988ce80df027408b4053806a01bc538805312a601bc43880350b7a03643a1879312a2247c4aa82a312be0d142d985830212255c1cf885d12aa2aac5958a03152609921a2c953006a01bc06c895f0e8621c42de841b062e16cc2c184d701f903660298aad12a625541518a490f5203642f68431063a29444d2405380de00d45388959006a0d94359806f12a621c42de85b10e861e4c2b3891f12aa014c491842b0742160c1a284d712ae03f418e8317062a214443d887d08460e7c42e88c309121bbc5a588928847254c43885bd0e86160c4af858d121a21a44328895133e144432d82ca873f16341cf865f15390e663bc87f886cb00d44a9806f0b7a0e6403780350f262ec456686b5006a25642eb81d118ca2f7435d8953123e25543e68b1513a2183451d8b0b16c616c45a88afd12ae17e45188a6318da2c6c5a2806f0bd217946b2895f15ca106c69984d707b603f418b8cf118f233246408b7d1682350c1b240fd8b1a2b2c5378a9d073d01be01a895312ba108c037895f0a1e03f450381a903560f961948af881fb254c20d886b0902214c2d6878d0b42255a037c95310d600d42a2895f083601bc18e87a10b4101be4a98035084621ac2a284b108ce065c2c6874312b201bc359895f12ba06ac0d483290986248407e8d6517ba06845b18ae512aa34cc6788cb517621ad42eb81d118ca1aec4c689d10c1a28ec58583fd0bf22d4457e8a3114c61d2c1ec8879034620bc4b98c6d07b6332463c8c81146e32f42318cd112162ed41f245a1947a1d0c2c683cf09061ec45948a9c87cb34cc56689531a8616841f286b117be1d32233c423006a25642a285b112a601bc4af841b0e8616dc58e82a90bd2163423386b310d6248c2c4848910ba299c1e483cb0dae) (ReplayFast.packedGroup 6 0x1a34348896c87431b2c364818c873325641a3892305ae1ba41338194814b1b14361818c80330064052439592b21bb44ff86e486bb0d744ac434d92b60d444e2834c86a30d444ad438f8d8225821b9c1c90a950d96152828086bb1b041a340a392b21734051435792ae05a426c825a85af202c16b880e868f256449186e2868b0a340fa827c8663024414680f2864f14d427c430f8a7224a44ac4301823a047c0c842fd923a243427f42fb8806102442a42f986ae0d740c842f7820e2c1217ac94d0b85054e4a581528147253c05140b18162062a101caf715ea265c56741078406041c12e822901662b7c5708acf00162b145598aa515222a244c58a8a80172b3c55b899315710026005894900110bce00589470011001e3ce800685df1e6c00342d78f22001a001c76b00050ae63b48002851f1d9c00142678c92001a132c6230005092e30e80028473178400342378bb6001a118c5d5000d08b62e98006844b173c003420b8b52000a0e8c597000d06e62ca8006830b15d4001400180061584000418380061574000417f80061564000417d8006155c000417580121554005416f8aa200220abc549001105262a380088273150c0044137881a0022002c301000904be17e800482570bec002412985f20012093c2f70009042e17a800482130bcc002410185de001206ac2b90011033e0c280048197060c00240bb82fe001205bc17d000902d60ba8004816304e400040af81760012056c0b7000902a605a8004812f02c40024075815e0012039c0ad000901ae054800480cf01d4000406580e60002029c06b000901060338004806f0194002402d805a0002015c02b0001009e0138000804300140108006803f001400f8006806b256c4d1895b006a07d401b4035806a07a401b4035806a256404b895312c2010401b81f71246257c43584d70826158c037404180a6257c4a989570342255401b88b30082258420989df122a089204bc95f032e00dc26b890700df0c6c18a87f080a700dc0f4896112a6257c01a803703ee2564491805302922a044af4053958e255a01bc95b12be04b44a9806f00a600dc4b0886b0bd624e42d680350efe032c594406f80a600dc4b08939006a01bc4af877f12b60c5c4a987330bd621ac54084d70b1a2c4c53783cf012e055c241406f92ae254c02985eb006e258449c803503421dfc4ad8955115625644af806f12ae020e4ad877f0fa901be3e7812880a700d44ad816f00de04dc4a987431aca2f746328acd0d6a26344e88ba10d761e4c65a886b0b1a0f3c6998b1f0bf200dc5a880d512be350c59583db0826135c664820b12aa2b940418cf110ae31e426a810916c62bf411b85a514762c2c4ec83fd00a608b44728bdf0bba064438781b5025d020e209858d01062d2204bc4d70826163443585ad10a612bc041c1010fce2092037cbdd18ca2b3435a816f010626344e88ba10d76254c5728b5112aa247c01b806f0f9a2d8c57e82370b4a28ec58580d5054609dc0d181a9109e33c442188490bd217946b28d330bf2257c6a183db082633240678cc9006e258426b8c65159a1ad44c689d117421aec5728b5112a62bf411b85a514762c2c3a1882f1aca34cc2c6895510d6248c08581b910ba29bc302809d11f631e45a989d912e629a404b89530e8616f44a88327024e04ac54d4097996a297c04b83d917be04ba0dcc743105e16342c381d0819f2ecc5b38c6d16362d1463c8c81094208e2037c03702de254c2f485e5010635945ee8c650d6a26344e88ba10d7634cc2fc874316a203544aa82a3123e257c6a18b2b07b6104c26b8cc904162a4c0dc8b3714762c2c03787cd12a901be5b18afd16ce31b458d8b4500de33c463c80cf0b7a0e7c4a8885d04ca12bc20f847d0c0a2cf404e8347022101be26b841312a616343a18955054621ac18b84e7020229bc07e868f12ba0f2c48d8b5300de15c20dcc9530bca104c26b820b07b6247c11884d716562554151805b02d206840e681b915260c743d08483072a1ec454e423196c6258449186b313f632d45ee8c65159a1ad44c689d117421aec4a98ae516a22bf411b85a514762c2c1fe861911fe33242f285e91a86359469985f906aa16343a1886b0462135c2c687430bca17a44358847062e04045658a6f0d161a3c0e8423199e2214463c887d019e08b457b8af50c2e121c30a88c30795082e18e87a1090612bc3d88b2683a31f0c54e83a08373104c11888a916f629b2041c08301a905be06a8957034222ac4aa40d581aa256a0a4c41309ae052206ac1b9026e256406a895310d61d0c2c6803712c2257c4aa89230d66350c1ed841309ae05246788563063a215c26a816f0213104c3e6810906622bcc1e441b992b2035409b8953006e258448f89230d66257c4aa8d4307b6104c26b814919e21f340b7cb6317ba2b945a88acd12a62bf411b8a630d6a26344e88b2d147631946368b1b176225642eb81d10d762c2c5a28d330bf2359463c8c8116fa2d04664820a829321ac18b8562826f257c096c4bd032e104c24440d592be25544ab84dd03420a943df841304ee03545574129918e21ac4b285ad0b7e2a0c09b8a9c8217254c43587430b1a0f3c359895d10ce16f448687790ee6160c44a87b10d5e04d441785130a19040618b8ae709ae068c53a40cf996a31b43a58c8107b2))) (q (q (ReplayFast.packedGroup 6 0x85405d821882b70484091896a827f04fc0ad42ed85da256a21ac203086a049457145e78a2a0eb22c1c6510b050f5632883d48b03160438e44e590fe160432a43fb8b020fea15ac7e1056909763f0825d09ca2f9a15bc7e1056d097e3f0825e83c709743f081e2855b1f8415645498fc209742a4440b8fc20974205454184ba1f842a0453f8fc2097429f45e184ba1f842728be0858f1f8412e82c6841f1f8412e820e886b1f8412e843484071f8412e820285c71f8412e82e31779177e00586da85ff194417f45698b0215a22eec5810cad176e2f185e70319175607a897f01e5174e26c816504b5173e094819084af2f1c12b8bc88b9b25740488525075517164b086c11246186a2e1c5c9101916f614685388b730a8c061827c88bf09743f0820f08be0b1c443435b894e274c254435986b20d6c4b542c181e2261c07a42218a4a0882027c51103ea085a005c7e1058216e45b18881009e002a2dcc2b70015013e12f82ac8057013c01580328b6f0fbc1fb896a824b2bdc0928af48b670f8c1eb40d381a60344429431990c20c6201ec057007905e61778179102500f601e80328b630bbc0bc880c8b5f0a944aa428792ae1a2c31f8536826704cc3e5422181221672101c22104060a1a14ec5910b1a03ba12ec29d0b22097213acc6d190108e63198274806f03cc01b80ee843708e44ac41c38436070c4b645ad9a6e351a2d5c705032916a604584c8849b022c12682288b432ddc34f8b788b3b053c10a45998a22140a2cbc14f0c41099e31d8267044d08de222823709890c663c080c686270c64189818a8b2b2ddc34c8b788b07350c1ed872d1a9635743dc45819a020fe468142398b92203c11c863a8aff0a4c144896a8267278c3e4413195ee2bd40988133032106e64aa82a50221036e06d81b90a6d01fe03f86248afb33a467c457b8666203a0e8c66f03a219d22bac9f10ce115ce3478670857f0afc2fb4567974a2eea2b2c4d90f1d02ce2bf80b28ac7256431f86f10c89031e3e180c70f9510864ae8335066616ec210456192c207d43ca455d89a212cc25745298a52257a2acc7310f0d155e15082828aab106420b818a8a4f149c2878618885f257428a8089075910b6217842d0315154604883ac8a4f149c4af43f987f221cc4ae4321863e0c840c5454f92ba2184262454d81ee2624078454b811a03ca2a4c2e3176d0b1e1638b9283c7078c5b7454183c62da229fc67f09cb19f4205c67b05c719e433582c785c6083e16381e3886a083a0f0c69903c2078a15fc92b0b89029e20580a683cf13940f341558a7e0552110c221057d0a1e1108286886b08842b243d58d460f5217fc4350d510bc66448c9e85c33224650400b80162e2a160c00b17110afe57482be84431b341108abe855b0ab45b942b7855a2dc2005c2ad00162dd212fc25f16b10ab6160857d05fe0b8415682b716450b0612f8b5c856b097c5ad425d949e097214eca4d04b9097e14e82f1055a0b0212ec2b50a82097412f44b192aa027c2e484b08437206c40b821b0665151e288852911e902c625484af035602c207dc19701f515160d385af0b5501f60d3808500f90b4e0d380bf013a01f20a5c95f08fa052a164c1af05a6105c16443d3839e0f4a2a1c30912b50ac615482b0823725540178029023514e613c89a704f902f60d980bc8a6f1a244ab45018a02258228bc6e512b1144e34289568a1b1a1c4ab43ad875a2572274c1af0ed9071e0e388d48393072449641cb8396153a050c09f129e02820e1c1c311090eae1d5895c87630ec44ae43b5876a2572208c1c308210ece1d9895c8067067c019444f889e257a1a5c1c709d10c9e1a5895a85ef072c4a042c591e62582161c1cf12890af647b8960857723c44b0411382262552156c2c30a2e2bfc1018b0112aa2b945748ad3057a182a029c053032109762868a8c838303840f981c0845308644ce821c8383069c1bc81c083c71a7c0f18195036e0642113c6e312b108461758472841b059c0b289590eaa255a0b6c32712c1041e07b898101e503ee148827881cb054410b40b3833e15ea005c2110b3a08340b682b7164a089c15d82ad020e02cc114825d160a2c1c00580fb156e2bd454480e4855b0ab456082f704062b5a15dc2f704060aec56d8af1020e2c1a108cb6116be08442cc82b7858a14dc2898af1056e0aec56e45379606145e2c08513856e2b6456b800b057b088455e42b784420ab45614221856e15cc110850d151d0aee15e82ad85761534156850d9512024c54541c5978e09645e441c1811201f2023c9570382011c0e2450b883a0b5422d44ff8a16235c28044939aa6124c6aa423f847e256227ec4fd12c107b60f581ed031513e625a84c112d513ae1808191008a03e2273c51d048e0862228c95f097a107422844cf92be105c26740cd819203340c543b780920134237421b8d3625b210bc217130e086a0a5c14b076d115e4af847d0296115a258c11b032a06dc180435792460d5c4ac44a18dfe1be44b644978a4a0eb2243c7730fe9119e3bc8194805b204c4f58810805700ac016895b02e2257a21fc6410dc510c624b896a88472554152811a884306543bc87f6881b1d6c1364409882a257a08ac955054a04521ecc6ed12b10f4e49a8944869f256c26b834e879f256c26e834e879317ac49c88548753) (ReplayFast.packedGroup 6 0x13dc02c805f00c2018c0d7895b017219744aa855f030213b41bd801700220cdc02c806302a218bc42e8453035e018402f84f709de25ec05c893912aa255c32e895b12be257443081c700c613b402c837b002e004419b815108a606bc030805f09ee13bc4bd80b912aa255c32e895f12ba2184316862b049601b426a809512ba1a34347869102b20cd204ac54f0eaa02544ac81b1048a132204ac37b12ba218404a897b09da06540d9851280db0544229862d01ca05244ae88610c560254125895f0c5e12cc25c893912aa256c4ab885510b2247c036868d0d1e1a4441283350666235c47e89030c72203c468888d0f4a027c12081c3039e20b40ad83ff086901b62298149009a02544af862f096612e442e89570cba256c4ae806d066a0ccc0ca88d70c7223443d682410ce21c2c29b850d00ba137c1a483ff0279071e32d85ff0daa0bec45e887d10f6230430987ff0c6218e447e89030f4a1eb4394899f0ce21cbc4b684cf08fe071a0c0c5fb1366237c26286310302135c4a1881b103a2094239885d0ebe10f423f86750f5a1ed414d87310e5e1ce424588c50676135426781c68bf72574430855f0cba24e432d85ff0daa22f430987ff0c6218e447e89030f5a1eac4cf86728abf1204364865a8a27256c02f8061099e144c02e84d70691133e4ad805900be018426f834900a2133a2a7c5370a1a017426f834882b323f4481833a827b101c4b5406d8c5e217422989570cba06c42c586710e7e1c2c04585370a1a064402e84df00da157a05cc95b12ba21843a680b911b623ac4aa895703022574318881d104a256c4af80c30a9e257c0a8813d0c5e114c3cf885d02b1153e39984d712860ffc23984b90ffa0a3413e40b992ae256c3a6895d10c21d6c4aa80c30bf61da43b5876d12ae256c3a6875b12aa17ec3b4876b018602e4061895b12ba21844ab863d12b62574430883f0e76153c345862b0c3a1bd22a7c95b12be257443080950f3e20942c5875d0a9d18f642c84d50e3a256c4ab868b0c7a135c1a4805d051a1bfc29b471d8eee01c419a890d11ae237c4d9871d11a203923bbc09512b6257c3cf88250b161d743af40b990ea250c0b580b88edb0bec399c95b10ea135c4a1816b0692217402e86750e6614da05cc85d0ce619d405c829b031a16e413e82a9007d1dae4ae88610d161e7c19a873b11fa240c4cf476992ae1d9e347858b0ebd17ee4af895d10c20544317845310ba17ec4af895d10c201ec0388335121a235c14689768bf704f404a879f104a05662c585750bf504f6061813d02b21c741a289590552248c322475f8ce626d23aec1510c5a18bc2fd84528e77257403d8071103a0cd446b880f0e3a1cea30ec54f11be18722a7c67313661eac46f854e8eb72574430895711c218c40c0881d104a2554061871d12b202944418185068a0aa44c185368e9b068c22445fb812a21743cf8825036219c414d85fa8e7f18bc10a885d0e7d1d26397873912d91d1e06189548e83012c22c473f853619c239dc5c912b11cce14d86fe8e53256427784f712aa25f238fc09b11f51c7606182a306891bfe154827c8df30aa43aa83448cd704743354245848a022c33d456d97e60a6c5f842ad8ada25a41568b8483d707ac21488968ddb26bc109464987c61922374c3d707d20f744b543b3820204241d940b38f4602ca01ec19900791b960c8849d011e1b8e04b86db815201ac05e46d783420a0a366c28b0fe209e2365c77309d1155e0f485568d8f174467240cd851a033413c405d80ba255235fc09104291af614680d104f11aee06e88628d6b021444946af90c2216a354c28d03ea0a0a15ec961057627fc15e46a5991a1f6c64744bf897e257a2c0c5810e5117762ee87288d47177438f42b7856e2e122b6c2ad170d0fee2b683fb113515a667d85688d0b257443087730f42031c2434439802a1a121f8c439087a0fc2240ca0109011a7e14687f104f915464ae85250aa114f629a853c807b030401e45d3833a174a20bc41710791a2618a868885eb024c17a45a7856a169a089c95502322654089469b9246186234cc4270852062a344c42710711a1e67c85688d0b10b441c467f81a203e233ec057023112fe229845902a212fc337467b83ea03d6146821881db03d44c880ec81c3038431246798b021c7a035c06b00e60862335c08b020d19a667281df913633d41fd411596ee077c5bc40ad92aa016c08a40a9815202bc10c4097812e02b410c46678d7e1af40c6457d99aa139e2be856889cb1ddc272443592aa0a8c08b43f18992231210fc5250122087a1a3cacf08690cc61ac83f08623030c198410b88d2042c238403f92b2172c3628346806706ac0068311007e00ca13fc7c502f6036c0ca427784fe264413b449383d2139a019c18b019a00ca218cd531aaa124c21844b5817e03040c544818902214c3d183a087e312d427c815b07e20ffc2084661937e0ec232fc16708d9196e2f885ef0319195e4ae82db0769195604880930a9d1946088898f0225193604f880a876b25741da8989075d0fae02d83ea8c9321b4429462380a2101230ec7ad0989185e0d881908c2b014408c448792ba21842434611828e0852307c05b12a9182e14b82148c070dac4b545f7853608521e7c05b079d17b626a82d6818f1f2c06382ef032914f629e86188177)) (q (ReplayFast.packedGroup 6 0x1dcc00141358bc61cdc33285db026a19ba001c0030f851f362af83610c051d0626482e908dd01a64aa826d00d20c0225ac36f10690fae3a0862e810302040c5406980d20faa040ca35096a02023e4c46100d301a41a4447585d211d23e3c3f108dd1f1604f880c8f7f0bb41a442558552095236dc08b0db51ef61d082ba8e070ff4387452d8e06065211dc95903de14b4123823a8f730f9c19b874c86cf12741b389748e7300f40c54603978e2f240e28a19049e0d9c30142958e720a523dac9390f6725842b947b18a66101c2a947a9904a19c217bc29b05ed1e9634786728f3b1f7c3f181328e93243421046778e9219da3cdc2e90321049e4af84130ae61ebc18e831712c224e4430848b0daa257c26a891f027625643608793121a1e6c09d89591246151c26e895500b6049c04285af0b8609b40328301051a02ea3cdc93d0c0904ee4aa805b055604ec2e1809d0c091b8e24e86e303211e564918357055625623c9c9610d821a6a14ac86f05291bb626a840307911a064b086b7122507560ea896a8c57077c3158ce485ef1bb42fb42959262240c17b421992d625d414a82188c43012c10941a5813e0aa447d40eb81d602ea0cec1a50339096e0a6862084ab05ac340825a84a3095412881908823048c20846a19aca1a82321c5170c8627f44ac4791811603da371c08b0dc515ce3b68954808f255402385728edb030c3b6478992be053410b804d0c411e06176880a8e3f255408e871e824f040409383268ef7057c23e846c8edf090c3b747778202049c1a9419d833a062a3b7c14d042d1db60d082a50d511dae4aa811d122d1da65e882448ecb1c044cd89f48ec723140c846d78fe21b5a246cacf09191d8612585490bae133a0f0c80104ae07823afc58903291d6611a81b312e51a76199869d0b450b0e43e89270eb20b0a20ec31f083a129a066c7f101991d7614587f10dd5116e25e814f0a4a116a309c8b9036228622fdc5210c2516ee4ac87550d5a1cea11bc5bb0bf5031e11b80c708891d6e67285688e9b0314484470b92763212169cce9124a1c2c66a4205840a0b4a39dc9590c7e1bc439d43d993d60f6239fc0b30319064e31f86448287064c0a14651920a194239dc3d913d6158a34bc8ad0c4d1a5634a869712d91cce63286b08e53275427d471d84060c32385cc8514bd1bf6664877082db0cdc0b646cb8a2a024410c424b973a102c2678a090495157e5e38bc9038a157a0f0c1e116ed066e1038013033511e63d086ca8067004400780328483090423c422f845e11e237bc2410df9130611786fc856f0adc50742ad855a283a122cbeb04890cc62608330897f19d425f448f8402123a228c45112c1183e4ad84d50c1e118221cc01108711bd620188ba8ba7174c4ab415382a2054a311c955023e188a0fdc1fb010a0852367c0850bed1b2628884fa8d230b9431a4573860209b206bc0d701030264040424b8ae6092a24cc4991aa5139e5e8853684d3335c273425d84ba09a22f2c5e50bd206322cec5110b39160e45a85828ceb257c22c899908a5194615282828b8f2fa412240b99aa602e46aa4347868e0c322d0c5a1117107860f08b788617027c18545458b8e151224cc4991aa918f66468c8f0d4a1f5c4b644ed89da1dba318cc6f190118ae6688629992e284465e462797ca09a22d4ca15174e2eea040c0810c4914fe290896a893714fc12544998932126c0c842c18582010c2d485d48c3b056c47d46098d621dc22c9c0c3051a1822059c593016515ae2b5895e8c270fa40e545fb903a18da2e1c65112a9026e04d81908a0320742e143a5872e0e9428041eb83ee1b0414582788287050c0f545e1836606522efc6f30de21e7a2cbc29f12d514164b085050a5a192a1a3c9dd068d117e4f989dd08bd160e4fb858284bb27744f9825c83c727740f1454993ba27cc2a4440b93ba27cc205454193ba150229fc9dd13e614fa2b9c9dd13e61782163c9dd13e60b1a107c9dd041d080e4ee820285c727cc4ee82e28adb27cc2ef400b93e6002c509450192c214044db84fa828b0514314456b829e1444317455f849e25aa29bc76104d1144e0a3813c843b032c10e450d82d6248423643eb87d6256a27bc49d045100be017819085cf35646688d4719ca0b9a19fc3f5067d13b63b284cf8ec6092a19fc045067d123e15181970522030c141448d93ba25545728125041d11ce274818c847f127411f442d885a2772228c50f08360fb44db8500889f257c25e8596886b1c8c5ee442d95ca080a0cdc42d03350c2e02e81188387047c0e142fb84d226f2173c1df1a6d09a62b682e6849715b42b542458ada0c2a120c56d0ded08be2b68268839f257c292814f089e273c31741c783ea0a3437541c3808615320c0c95500b606e20acc9611272186a09ec525042902e6246848f032101b6036837b12ba02e42da806309de13dc17e895b10c225ec4ab84ed00b2017c03081af0f6204f436981510c5a18cc3178451031a108442e85850ae5052640e8225101d04f64ab895d0b6a1ec417e8861045e1d9c4ae85b50f621084345882f0d9e21d426b816b08e6189c23f895e817313b403684f709de017c030806301260a3410a895b1286135c4af843d08e501b6276805912be01b404ac14f08a101b61bd801700220cdc4af895d10c225ec4ab84ef09da) (ReplayFast.packedGroup 6 0x2be057836690470ccc40648218b4e22420e4c1c9104e208c0ca481f861a28b240ac9590eaa089a408c95917661134404cbbb0ed1080e1018a39141a259c38e480596a21c723e7c57d16191efe26f8a310bf21f3c5a8422f8ada08ba0f1c57d03c51d464928c86848b2f4c122462797a6189a15bc2b717511a0e15b8baa80170adc00542ad855a2ea22d3c2ad17551466156800a88bf117c34144df88be2e9a216c42d0b4d0ad621682b48407080c2d343df90ba137c25742dd86120b72163c2c70a310c1e18383de867f0cfc4b045798af22572233c01308cd0976163825c8e5719743a8872f0e55154e1838552848f146c123428183ee0a02367c7310d9d13d621584f48f0b003c3df402d90321e14016480385fa10823b7c5c9101d08be36f876f045d20064ac8bb3089a1b9a2bec2030569023608e808d01f113fe69987110cf215f427f43f987f203ca3c1c1490c71193613684d50c9903ae18080e701d51b4e00a800d146a04d2363c04d042d18be3ba86c6828b1e0c0a2423f847e257a095c12b0c5d07be0f785988bef054404986d30bed1fde093895c8feb008c00d828d093a022c0f482288fdf255406182a30e3d1fb64aa80c30c45145e4ac89570e020a1c31f805d0a2e027c08c47e190ba12ec3e5421f829a127410f4675996a1dd433a44818e4212023efc0c310c51f3e0e98956827b024409e455387ce1d32270c40709c2154a21dc583087628a2339c95d07ea1f3a24bc1ab089502264ae8089092d19b60a8845287d719b4339433f9246029430d42f985361cc413e42dd92be0b7425d841307d60e1c17c833e8e031c0412489588e1331e44ad870905e2289449247db86c602ba03ec7f100f91b5e15286d68edf12dc2e3442f92ba0df4217430d885a0c3220cc5250edd050620c81408f0f1d543c341eb832e03740f5869192c625620ccc199120d02f64b082010179077621d81dc8a6f2e74226849a864f0c5c225416d80a20c9a05ec9610a6a0fca047c16d12c100ee4ae80a9011e00ec05e42d192ba024428a82d0846b256c63c823505e114662a4844d0a6d0f0e0ed896a8757257428c83c307550b3e16786908cdb27e4336437380460dca3dfc147002e28d428888c48dfb008c012895b06120be417484d706a508b6322822d044d12ae18e84ab14a10a761f1829c8bc31fc435e43df86560f7c37e40cf80f201c4412858b0ce100be067802e83bb20242f081dc8527167c28141cb8526072a3cbc46503621eea0fec79712c207f44ac89230e420564215895f03ff1e644ad41fd92b60a444aa803d09ae247c0cb860703fa07fc3f98605084e26923dcc92112460fca3cbc95b084a065c3cb895e8f5f02443d747ad92c2167c1f647ab832e257c25e8a728e5314a4287879289fb25842cf84fc828b062c2f981448af30b6c2bc83aa8dfb037448444f583ee13d233ac6fd19cd13d627a861a8bab0c5c1bb4281923e1c8414044fd92c21ca427e456b92be064426486748aab05ac0b48226892b0b7c2b5442988521292233c555144508964ae8445044a119a1bbc37704610aae155805b0399052e4af84bd02950dce18085d50321091e123849506e5088614b82208d93257c2ec89c106091a4e36489608c9f113440089588beb14440fa864e8a8f14442a38960856f0adc5bb82ad04be2d444d58b7883cb255c34981e48997217426540df92aa037c2fa47a98f561de43d687a88daf034436b4677860e1ee2163c2c70ced1ce616387388f2b1e544ab45fb92721b52182c5fb12bd08de11b895c810f0df404342c9860a0b2203fc0bf00fd0f664ac83d90c890a5646682948ecb13543df47058e0a1d9201ec31b0079066e007819a8b07007c00d81dc8ad3009401081dc89ff257c699858281df164407744fb83ee14a447084fa861f0c3c27f44498ad233946738aa685770aec215844885a30b444ae47d98d8e15a23dec7bd12c11b8e4ae8091075a0ec405d81290dc51f564af852512be0b5404a46ab8d5619c233ac2db0ce9116e209819109920b6c22d47cf92ba0b742a847b5815213aa168c2d10759152e08e854a8daf0a3436b423f85aa114a102c23f12b1021e043820485930bac16446bf851a14540fa86be8f5f07d428a80ba8cbf14d432f42d992b6135c175834881e3257c0c882d9070d0116022811f01e11ce633b86268deb095c0ee464d8c9a103a057c36112e900ee01d80ae8bab02342ea40998c0a1ce203fc09900fd02564af80948cc3257433083ae815f25740578661015e00ec1d741d98d2607644ab4677885a0ad45b68a39174e0b8c4ed823c8cdf1974417423187c61d32112c225046218da09ac085026919964aa8ae5024a1502305c95f0826132422745b9882624f4190856486a3256c19389c906a1164e32e83a90ced15ee4aa805b054a1bd4136440b851a07a42dc424b959e25545728125049508f621682b516da28e41868a15047a2e7412ec40b04ba282429b41b99126164a09dc2670af5049e3d787b511ce1dfc3d987af062e29ec26a84dd063a0c244af813b12b21b044aa805b123e1ed409389230a8e17ec2b9861b0372182c05641b9923e218409987730cb606e4132809f0e320d72305c11d060212d417483268bf7053423e84528bc7021407b45db8ede1b8a14cc4b9053217ea09ac14f0c15000e438858d026a))))) (q (q (q (ReplayFast.packedGroup 6 0x652269c669150e0522258c95d082a14d440144758a0e14ac58b447188c61a1a235c7010b5510a612b8428850b0db45cd828488d31f8c274445f972e094448043fb856a2e741568b51085a12dc5d283fb0ed22e3c472845e87b325640c686670c820f620ecc02503b21d3a21ec4c908ea0642107cb9d16a210b45d2845f041e0bec12b8b9d0d2a0bec214c64f171d108e5cb880884c32f1c5e485c111721c1c13043fb973a292c12240538c1e1f2402943c5812618e21e1cb470e6505fe23589cf08d105f60bf817d0bd216fa1d4c3a910aa25b21e0ca5f16d62e6c5cb8a1905f50ef65b183bd12ad025e04b8444848b1da45988244839f0e8c0e743bd96a217e440f43798bd624e43c54373835210a2071c1ab01c609ea1b8c37b06fa224a1b2c85d0ce10aae69c8bb883c307842fc862e85430a2c2cd428583d20da45cb82850dc902264ae8379011107865d88bbb12b20bec0f0869485270ad4586425592c21a6a0fcc6a70d71076e061836483af0f0c216411982d60462076c59101d907561dc83bf12d5073666e8cdf077a0f142bf419d8ee20fea023c0470337049c4ad416992aa0314355416580420dca0afc3d90b1211f4286411b885610542e2404792aa256c26e895f0826257402382a102d21d1c0d081cb0a760aac0af862303b6046c26a83ff013e11dc238415f8e3e11ec4aa805b09c613240c889210a5e26840eb82ed0c99011e4aa895b00b613740fc86b712721cc44af8959124606843a382a504aa011c08e88a9084615ec26a809f0e4a1eac38c8555073207345a7869c808f07e44ae895f12722564394895b05ba31944aa805b124613740d08255171e290c0e582a50e8e175c572857d1762146435b84130e62277c5a78293199235944458799158e12242698b5119e222bc101848d159e169c5188b2d0a3e1bdc58580470cba16ec3aa815f065213bc0cd81650879057e0af81b1003a047c0ea415f92aa0a9402d815e808f35944aa805b0ba6067402342938342257c0fc841313be257449c89590e52256c16e8c6512aa016c49184dd04aa2e3c52181cb054a1d1c2eb8ae50afa2ec428c812517aa216c67888af159e078c2d38b2d0dee3594445879909a62d4426f8cc90a3e2c2c14980470b760dc40d8801d023e065425885ed0add0dc64ac895d03f224e44ad8bb10bae248c0d0895f0e8e255415281cb00b6137412a8a43171e1ca416e8c6510b633c420989df115e2b3c5a78d6509a61e645a88cc915ca15f409281e30b4e2cb426f851f0a321bdc5858bd511160a4c023865d0e62057e0af84ff055f31e44ec41d5896215bc26a839882bf1eec551815f0d3a0732023c955024a2b9426f8bbb00b613745b283710a92139c6368b1b09fe337466f81d50782101c023429392aa0a94157859f05260a0c295857f02b60ffc2b741f992b6257c4b0841b09ba068421b83151116258420d895d03f2156a1e1c88115f507561e181b103a906761bd837d033a20a20f1c2031102078a30fcd37175d077652f8b6b0fa607722b6c08116a9075666e8cdf0f760f141de81d487f733941fd45198a321b9a005c00b0dcd131e2b686e68833146436f436b80161b7a17fc56d0dbd01ee6c882fe80e301ec038421f803a087a04bc81706d500ee035809700750bce20c895c815f1f6c057400980120bcc3eb86fb0942131a0c1c1830002187a233c00f08cd0b8e26f82e280570c6c015445f89be117a377c83712b5137e21684de88e31bbc238429d851a0a7239ccb8f0e71138e271877a83c7078c51c478187fa1c42270c50d09c11bbe4908781134113864ac86ad0ddd0abe29882af09c1219618a808090132e64551451f92b22ec42eb880889a712cc26984ac839712e428f83f70395218e572848d0e3a17ac3c38b649003002c4004827959e199234bc827099d07760ee86968de7257c28885d885672f243808bc6814f029c159425592b21ab42e486f304a919360ad864c90b70c5c118462f949618ba42bca45197912765b6849c8ddf1bbc1ec4855918619c2429c6b712c119be5d9866f12b1212615087470505210e40885d70ed120465188810811f2584212808e89ff1a0465a83fd1b221a0427f8cb514bd20fe51b8a46907b0c5420b477b8ef629da41bc70b16d51fa666e83c519bd1e46176882283bb077451843c399ba337c55183c5077a0f0a337ca310cdd1d465188a4a8e9331b43438b1b0fd119665158d650cb119d643683e310b119be5dd862f889a0bea0efcb9d0d2905260a481de8c1331e430446218a7a23222f3c11d0f21106604885e685ef1d244ae42638e620bda121c525012210640a6824304c50f4618e886d07a2214a2b7c74701591216636875087d720940ca858b07d510f621e84848aa315444ae45098e6219ba19ac20911250816637856e829318bc33a411988d62754237407180e2052419a409b8a56142458b404d809a1882017c95901360812014c02f0052046241ac5f90e3a28b2413c1dd14591fa66748cd516851aae4aa84030c45190e65987e919690a6e14d873104f100ae0d5802a84c7098c10945e3851a178a12ac63b04aa190a29fc51b0a7d10b62168a39141a259c186429d81220a7234ec58b0d551a56525862785f6189c598455187c6154224eca391102080a1b5c81b0d2a1a72057c0af06d612721b3c5c70e11) (q (ReplayFast.packedGroup 6 0x8dc3ee82390d0e279c0e385c103460f5435c873305cd05ee02a8047039a34cc4af83db1a8617444b0841b196631945b189590bae2ec40058b5104be255c2fc8afb0b4e183437b8cf112b631e40ee8bdd086a24cc38d893702f62d8c5a8825f12ae17e457d830d0b5105ee3b48b0b13b20e7452f817a873b16ec6468c8f0d4a1d644b987d708fa138406c429b96161b7a0eec95b18f20f6c6a185d118ca2d8c4ac85d71762002c5a8825f12ae17e457d85a70c1a1bdc67885c7161603b40bdc7810c1e2952076cc6516a2097c5b189570bf22bec2d3860d0b8e276452f8b9b061a077202ac95f07b6350c0e685d1199213f44b0841b0a1e072c5a8825f008e2d8c4ab85f915f6169c30689590bae2ec44308d3318ca33c44ad8c790e8e118c244817110ba12cc18e831b062a167c3d6864b0f720a6c1ce83970a6214ac02a85bb0cba1c6c4aa87a702b603b4391875e81db21743f380ed02f501564b0859f00161bdc5ee870f00aa171c17d89011616276413a8565107e1a8227ec1cd127213f4471895512b62d4412f804716c6255c2fc8afb0b4e18345ee85c718ca25642eb8bb115ca1c4417d84850186049435980d90ba233244af850f084a002c37b8b0b1a6633c46a183db09ae31e413a85650cf21cb41a281c70552068c0d581a90e760ca44b9883f0fba1a1c4f385c107aa1ae432c8d590b5a19a4668850d0d621d84567874302ba161c0d8885d14de21945aa44fd96a2097c0238b6312ae17e457d85a70c1a24e45ee85c712b21acc2eb8bb1039a34cc4af8c6519e2350c1ed8cc90ba2248c06c895515ca049438882fb090a08e438f441f86521d4c283860505aa10e211cc9590bae2ec4005825f15f6169c30686f70b8e2c2c2b2807b0d0e1f7441f852d12e61d8411c8ace839b07344ae895f083e258420d80bc883f24e40e683e5881625521b8c50f07c907360e6895a84ef0dc413c41cd98ca011c5b189590bae2ec4005827712c2257c4e68b5104be255c2fc8afb0b4e183437b8cf1199225742878cb51a660f6c231817106360c5427e859f0652107c0e685bb0eb21e5c6a18ae50e221c744218b0b0e06183c3ee82af94be0aba2a6c5910a9907364b0895d12be106c231817106360c542cf83f3091212cc29883db18ca011c5b189590bae2ec400589cd16a2097c4ab85f915f6169c30686f7196a34cc6788bdd0b8e2c2c38782fb0e960ff44aa86eb039a1f746a1860e88c725840d581a9065220f43d6427792b61c5c471895f083625742878c65008e2d8c4ac85d71762002c49c8bdd09821acc65a8d3319e2255c4e68b510bf2097c57d85a70c1a171c5858d4307b6332406c82770346255409280c315ca1c4417d874b07fa19e4396873308c6334434389e70b820f5435c86591ab216b4334888f0fd2176213bc71711c6011c4ab89590d66257c4ae893901b233241ed8d4318ca2d8c2eb8bb100162f7426089cd16a2097c2fc8afb0b4e18342e38b0b083632d46998cf102e2122418d831509661c3c2cf82fb04ee1d2c15483fd0e7619e44b9872d12aa1bac15381cd0fba1a1c392c9e70b820f5435c86591ab216b43348cd10e4917661a282a9053e0a9c39d882d0bb21e5a399c9590bae2ec438882fb12ae17e45a88c6516c6156c3b08acf0b1a28844b987258c521c7e63c82748e2f256c6648c65008e2d8c4ac85d71762002c49c8bdd098232d4699895f19e2255c6a1812d07b62d442fc825f15f6169c30685c716162b9438882fb18f2138a388c7cf16c6255c5a885f90e3a16a2387c25f15f616a438e828d0fe21bac571470d94be1c1e2b787dd0df71a1c03dc67900f51b9e6688696808f011c3ef89548d2f2e8c34b44e393b21bbc13a83fd08e219e45cb8b9909c601ea372c47d08fe25c43cb46978eb61a5a238c5ed0cf218a4238807a8dbf1c0c3a586a08d5717b4307428b8516065c37546978d4601ee4f38bb500f5199e5cd87d30c9e1a5a0fcc64f099d01ee2e0807b03f110ee17d843b0c4d15163338545031919460d086508d431f74307469d93ce170234dc62905cf0b9c32c436b856e0daa34ac68306d5075e0eb86828ce3127434146278ea2189a327cb9b172e2862317c7dd08c61744317464d976625642268518874f0e9c65a455b840a215a204c5d10ab50bf620482fc8c5f32d4314460f8d0e083e2ee872d0b4a083c35c45ed999215ea2e9c7510489137e15a81e30b4e106426f86f70b8e2c2c38183fd19ba337c1e3874b10561ce2107c9e70b82198a0f0cb9d03c2083a029c4d500a500265cc87d30011076600e802103b1075e15a81d7052512763e7857d093901ee6ae807a8b83357435045bf9a6e1df22d5cc6f163516966b28b9e8b37359439e43d59aca0f522bfca690e2d15ee386871687fb0ff438b456f94d21c3a2b2c70d0e1d156e386871089bf137c2d2452f94621692296ca45148d147e5228cbe8a1b28dc65f44a78856129a0f0c50d03c1077e28681de80e301c44ae421f804a087a0b2c01b02c900a600f801b005114360f187be8a0f06a444989050ea5138e271868684731acc378823884ab258448686b304a9078e0f1829289ff109c2b2415d90e20572277c0d90f3d13a625e841310ed077e0ef81d3041d138e55187dc8943135c20989a48013323464786a500121284296896c88bf2e6c22f415d82ba) (ReplayFast.packedGroup 6 0x1fcc07640ef98ca2f740238b6300aa00ac4ae808704aa200426089591a8617446598cf112ae2d442fc825f161a332441085c716161c0c1f986870fba1d2c0e6866e81db2554151827c810f021c076823912a903b6043802b12ba256c4af85350402135c2128861096206c43f78122810f063c015895d010e256449186b312b6135c2128d4318f22f744308cb3008e255c076895f07b634cc077831d03ea2b2c53780d905ee1d1c1d240ef808e255c015805512ba25641aa89230d66175c5d8890d046e31e44ad8bdd10c23194069885912aa2b9443d887d02f609d4077800912e6290c467873b023a0692077ccb312ba17445b189590bae2ec400584c116a2097c58686830c1a171c585878119e219e4396862914b61a1c4f385c107aa0c8c32c8d590b5a19a444c40d98b161a3c2ba8340810f021c0c740bd8e3a189a043cbdd010e0f844af4087805625740238cb312be34cc0ee402b80560a4406c89550e8e01540fe877f032e256c4af84bd095622bc32481c302ca021c4ac8b2b0322052a043c729029615aa015c95b008e255c02a80bd01b2257c35b8413010e0d54398865d12aa135c3f7802b10d617ac1bc858d0dda0f2439587570fda21ec1d4812311fe14f2015cacf18ca011c5b180bd01b22b943e7869516a21c7433889570bf214bc37b8955024a0b8c4218b0b010e0154015895f19921fbc1ed8d330a12350c35b8cf118f203f44ec82c717660a340f48255043e32d45a387970e19021e632804716c602f406c8ae50f9e1a545a8871d0ce2255c2fc852f0dee14246a1802b12aa049435b805519e225645d885d70eaa248c12a89110e2216244af8d33196a2b3c3b4897307b6152458584e7090a1d2c238871e80ff080420d84d70a6a20c403688930ae205040b3843c805700ac02380bd01b2255435b805512ae07f424789590eaa1562015c0bd12aa01fc4af8535010e0a8c1008747098601b444982830512256c0e5841512aa2aac3f7853b16560644015862306e20ffc23b865e80ff256c0238957017a036428489590d6e248c3aa858900aa1cc43c385f10bde257c1ed811b15ca1f3c2fc8b630ce22d4438e852f17621c444218c650bae25540928911159e152427384851a661a5437b8b0b12e619746a18cf109ae332403f84650f2e162c34783650de501fe2b78c790cf209d4396883f0c5e1a1c4f385c107aa0c8c32c8d590b5a19a46688629196a218403f831d0f42120c3d48a6f07b218b40e886d106661fe203fc0d90e8e02f44aa804712ae197439889591222248c02a86b70f0e17c42f7895f0e52046c3aa858909ae081c077828d12be072c2a585e707de0e8c1cb85910d1212fc03f88930ffa0a0a077c86101220a340e5848b09aa071c13582a7095a21740ae87a7079611d41cb80ee838f0a344af81cb12aa011c4ab86a9035606a41948b1908ea14c40ae8b5502fb014408f826c82bb217425987a702b615341e54123919229da06cc0d907c903f620983db18ca12146a180bd00aa33c44ad8c791992138c65a890d0ba214f446482f881b3257c06c877f03fd03666328bdd008e2d8c4ac85d71762002c2608b5104be255c2fc8afb0d0618342e38b0b12be0f6c02a8d4319e22b9438882fb073a257c4aa80c30396015405e895912461acc293877f008e255c4ad84d701b206d4378873b119e0aa404f88fb023e048c090811d14ee271c2598b5681b3257c4ad8cc918ca25642eb8bdd008e2ec4572871105f631e413a8d3316c62d4412f89570bf22bec341860d0b8e12144aa80c3024a002c2608b0b07b6015405e89230d66149c06c877f1a8633c44b9883f0c5e17b4343867913ce2ed42e0827707aa1d841918acf0cb2231c0be8d5903ea0d140e385ad054e0a7c0d581a9065211d412d832909ae0e7c07e815d10ba0c540d8856c84b732d43148cd10cd2223c3728797105a096a1cec2551a6632d463c8cc909c509de31786b10d0e147c4f38cd10b82134c1ce40bd817a25844af8a3d12be3324023895704ee16ec4ac86ad0eaa2584212815f07b6350c5b185d71762002c02a8c6519e22d442fc87310ab2097c57d88630bd61a0c306895515ca16a456786f7024a15243b484e716161214699871f107e18bc355415f92b625645cc87d30eb225cc3db815e880b0a4c5b189570a820f3213bc74712c210944b0828d0ac207d413b40bd92c2109405e43f392be34cc1ed807a879b17e42d4439d8b5a0f541ce43a5808e255c2b1828d0dfd0e766ac865906450e4e0fb872301f505ee5ee817a8473123c11c434389ae2aba1a0c58b0f4908264308420840f08241038271155d05ee17d81f501f61c4202ac95f02f6011c4ab8055025a14241f242f99a86256c63c87ef04ea2d1c664883f0e0d08e602389570a12030c1518201079a0be40d1882e839b1c742058ae282f7073402a886112be05ec3a389390826256c4b082010fde08e4173cb2b1556185c258423992aa25841008505039611441d283f3010e0dec1c985331126122430384b30512056c4b583ff082210141a18341086d05ee1f2805592be0154096c95b0259015663c8cc918ca05ec49c8bdd12b2175c0238bb112ae0734572871105f609d44af83db1a8634cc6788b6300162d4412f85f915f6169c30686f70b8e2c2c2e8805519661d2c3c086790e5a12144aa8125121a))) (q (q (ReplayFast.packedGroup 6 0x256c19089570cba256436081830126248c201874d01ce01e43b3895d10c202ac4ac8333032a121c31c865b05be15140cf8689031501e64ab865d12b21b04129407782de00ac0fa841b0d26085c4ac86c1124603743b689570df2144414682370cba08e403b85d512b501de10b895902de00ac0fa841b0d26248c3b689570d82234411b865d01ba1be42cc82990a220a344ae829512b60c5c49c874d07ba064c03b80790b16087412d858b0d1e2564360865d0836144416f87730fca0b2c38988c101660f6412782698aba2d5a12dc655042a05441f583850b1e0f7c39782c30b4508760d8807900ee25744308637088a024c16f821502a20fac42e83868327257443088d112b20874222877908d6064c0ca42398d9608a402780e512ba024c0428147052a18dc190881d1036205c40c8825030e1cbc4ad84030e9a039c11c833304a7099c1858286847319742c583410b1e164c1ef833b07a508de01581f508360a3425e859d092a195210ec81912b211ac0c98332842f194c0b7c37f0702224c0b742138ea207fa0b7c32712b505b64ad84b502da064209cc0d5027205bc4b5420d874206442ed814d12b2085c491875504a618ec2e583d8835b2cac2ed403f805607c44af828d028e04f44ae886112c22f7410989570cba005c0078013035a24e40d48a1b08ce25640b5820d12461b04322822d0c3214a411b821701261c0401f895d0f42121c3a2879d01b60bbc235403f8cb600fc39f879e84272f7401581f112be051c146813d0fed02de05b821c80df24e4360892300de0244015828d0f5e02ec294861880df09c4109842b09ae1294037421392461b04015828d0f5e056205ac6990685012602480b50425032e05b80ca846f1fc4308818a846305440c1421f8f9a0d8c30140bd8406255c5b185f90179084643583f8841f0ab425b8aef0dea2bea104c95d05aa1542065c0cb0425081e49c87de840307c428941ff973a1da4214824483bb2e742be82ad0f9e12dc5b1895716a217e438e85d283af10b42b3802b1739074628c84190bae2e7415640f38116047407941cd818a0f8c07941c792b61d2c1848c6483870aa43aa827c834b1444369404b80961b1a0bdc4bd162218144a1416787b617020b2c63102b9057e63c86ee82bb20fc512852c829715bc2bb85648237136c3d8408796c6021c4ab40d987aa0362076c5c10b5a0f546ac80d98cb21ae2047c63100ab156c5128628808f034414e402b808e255c0a580550b2a002c4ad831709ae0dcc2eb8b63199200ac664804712ae01542ca800b12b60c5c26b83731a86052c2eb80d116c61acc491895515ca04943e7867112be12843a2843708260f6c5a88c65034606ac53789710c661c744448509028211fc2978acf17ba03b44ae8cb30b8e137c3a585d101b2156c668808f04720e9419a84f10421023e34b8d32805725844a1844b155a125c42e81a316a2023c137825f176216ec3a18b0d17ba00ac56785c7061a16a417d895515ca04941bb867701b225746598c650ab6174426f874b14b633443ad815c81b32f74092811a80ab002c4ad831709ae0dcc023895712aa01544aa815f12bd01564b0894308962ab42128497066e0ddc42e81a3011e257443080d900aa13ec4f4830f09dd057e4ad800b062e135c1b9804712ae128421b8413034606ac53780d902820bdc430895c811f2584100808e82bb350c4af8d3307b6083a076cbdd05f603b4388402b84be2bec015414b82ba002c0a58aad12b5052e4ac815d0a6a08040a5800b008e255c32e873102be257417e895b062e250c42e826f01b201520b0c825030d057e0ae800b12b60c5c1bb895482bb002c0ae895b12c20c5c0b0814b032e243435b8939057505760b0895b09ae002c18b89610296011c4ab865d02be257c2098a6f0a1221840ae416192b625740afc95500160c5c26b837302821dfc0d58ae682bb036417b414b92b20f920a0c32b0461046e076876081fb11b459e81610f3503be664883f0c5e17b437d40ed88162ec2069ccb314be2574204862900f61744134403380ae00ca043cb5110690156104895c80571a0c59683e48017257c4ad874512be021c06986b700562574486886100aa011c4ab800b12b6104c4aa87ef01da0c7407786811242135c09184af036212f428482f681df2574486823710c2011c4ab848f0cba142439882f70f520e1449f862d0b6a120a076c7ef0826218424584d50fda135c29e8122801700ac4ae805512b20954043895b008e034c015842500aa25540928c6516c625642eb8bb10016255c57286710f9e183437b87550d6e0de456784050ed22c2c1ed8d430bf225746598cf118f2276466485d10b76057c2b78d3314be19e43ee872d0d0e279c4e685c116a20f542a4832309ce09d434d40d392be256c4b080d30402021c015895d10c2011c4ab8a3d0a121fbc17340d392be011c4ab808712b21d54356896100562574430805501a628f43d087a30cba1cc42ac85ef0cb618b41c283d90da2177a069c9610836011c5b189590bae2ec40058957010e1d54356802b12ba32cc02a8c65115e2b3c14981d70cca18341e686f70ed22c2c6a183db199217442dd815f0e0631e44ec8a5f0fba33c43078d32810f0154015895d010e09544ac895b10c2135c0778291032e257c20984bd120e12ac18d831501a6) (ReplayFast.packedGroup 6 0x28a426786b11a86147c018c9e719a219a40764007822a2552000c95f00ee26a42b984250bf6256c26b81fd03ea0a3401589550186144403b895b10c2122c26a809712b2248c4ab84810bf61c4c2f785f10e32039400082df0ef21dcc0c683d90c8208b441282cb030e162c050400192b2248c03b8861091613544ad85fb0e3225540618133000206c400d801d003e047c028816d00f2044c17680dc8003256449180770bf61c4c14a8861090217bc24585f10e321444015828d12ae07d4003895900560a344ab81f5000219041ec835d01b61c143ff82290d960f12003c0310d7e1b2c0a888d101ce061c1c2899f104a1c1447e8007039100c603b85fb0cb62184245887d0e260a542f785f100560a340fa80310126195424388df0ff611ca018c21502a2061c346899f11fa00c206ec3330f89025e31181ac808b19ac022404780da0b42016c0470e4200ac146802d0122011c0fb895f04521af40d5891f04fa16f44ad81a906560c5c48d81410b66224c2008073038100b64aa80fd12b201dc4b08923008e07dc35e81a3123e0a3413e895f0b7a00ac105884d109e20ec4238105005a257c5ee80fd020a2d4412f802b173a0ab448f804703ee16f4586860d0b8e051c659802f16c617a412585ab02be2574699822f165e01dc0bb8c650ab60814204816e805b02940d78893010a08a420980df12b2257401689230552255c0fb852911ba03c410a82ed02e605444ad83170806135c06e8517012e29bc1a040df857a01c414784c50bfa0bd415f80de81fb25542058721008d03ae1d08960808f011c07e80eb12bd03f64ac892300ee2582075c413008e2484075816912b503ae01587f5099203f44ad40479352257c023891f034203ac0f985b8808f011c4ad416f9a860f6c09541538eea1f620a3c9570bf22d8c5a8818117ba17ac4aa8ae5159e049412e4047909e01dc4af861b08561864082802b051a2e740a98bdd0302051c1f18091008e080418b8529109a20ec26b8ae714de06ac3e1832b05be1fac1d6414792aa054c2058bb112b201dc427861b08560c5c08284d714de2b2c4af83db1a8631945a8825f161a2d8c341802b173a12dc5ee85c719661d2c242895d0d2a1bdc58589571a66211c48f8ae5010e051c4ac84030362047c0288113081a027c09d414782de051a0c0cb5102fb2b9405e416f92ae17e45b18b51099e092c51486010b0d055613a80ce82a731940828b5104be2c345b186950d0600ac5ce84b70dee0c5c4ab85f9109e01dc699895f0c3610ac30c8529109a20ec48f85eb0cba1c4c4aa8ae5159e049420181dd04ba2c2c26b837315ce1214537826b03561e9c0a0895d19661d2c0be8ae704e20f6c572802b173a2554092825d1a860a340d68959176228a424d8147840a156c204812b999217443734115823e1852085c95d196617440ce40f188d2204a022c95f008a1b240784105820a065c35e81f103e60c841ad84bd12bd04160828954816702cc3cf41058d2201dc4b0893901e617144af84bd032e129a081c6c112462052079c31712b5035e4af84bd029e04ac227409786661e0c0ca405392aa2b9409281e28063025c4ae402f80622554017876d0073081c4b0402f805e00c62fc8956805f17e4017828d034225544ad876d054a030c02d896106ae13d4141402f851a06842b4802f09aa25544ad82a5018613740c080ad00b600e4029831506361fc4141402f96ee15cc4b081a10bf215a42c18955054a00c449089230f2a25640de81bf03d2042c0174031851a035c081895d0ae60a340d08955054a045414086190a52257c08280c30cea02442b480f30bf200c2079c851062203cc1808b8f0af21dba06bc95903d2035a08ac5f912aa030c15281a1006217fa082c31d0342256c26e843712b61e843d1831d020625742c181050f660a343c6842b09e6051c19f80d712b10416082878d07ea054a082c95b09ba1e843d1831d020625740e981150ad2160c0b7895b09ba0c74082842b0f1d04161fb895b09ba1e843d1831d13be00ac14681a10952132c2668155020a0cfc4ac81e9109105be0a9878e82af25742928091027a08a42238157075d054e0d08443005610ac0a3828d03420cfc4ac86e30a521ef407b8954828f07d40f4833f12b1041635f843302a5040e4aa819b0fbd03c625d80f081ef0a340ed40eb851a16bc14140e58346197413c40cf973a033a06ec103020a0d2205ac011002a005c0cb80b512b5033600680150199035e0d0884881530ec401b80a90b9d02ae3a58a5f0c9e139a053c4150056132423782e913ea06440a6804e814302ac072407381aa088c03980a1014e0ac2067c6290cce023a03bc07712a902ae124846b12b101de4af895b080603740b7802b03ea01dc06b828d0f0a0c4c1eb83e907ba093420d859904d101de20d816f03ea037403b895b062e1d341ee8345053e166414c826880ef05bc01581f508361a4c10b89590d82248c06e876d12ae1be4288828d00ee234432e895b0aa6100c2ea83170e9a24444ae886101ce02ac0d88a8109ae13245378341019e05442fb871308a61a1405987770419039e4ac863f0e021912055c79f032a024c0db80bb01d6064407b805100820d3203bc16f005607d420d869300ee237c10b895901ba1db44ab86f90a220a3436585f50452013c0728085028e)) (q (ReplayFast.packedGroup 6 0x21433d80d512aa0a9c000851103f6111c4ae842f0652055c2db40078002013c4af841b03ea25541468279035206ac1a2895d03960ca400382d500a1001e0278077000e256401886c30906257c20d851103ea0a3413c81a903562574194800b0d960d143c48955053e0a9c0e5845f007631945ce8bdd05422d4457280bd16c60adc12f8b0d0c1a171c65a874b01221afc03584851762021c1178b0b12ae039437c8cf11a66248c28380811992027c07f810f0afe145c33c879700a21f7416f82db08821a1c0c88d53176a06c4108813318f216c413a88b9099e350c13b4031809e07d403b800b173a2f741508b5115ca02f45b1871d1a66013c03b8cf1007631945ee800716c6002c5ce82b703ea0a845a8825f161a18342e38cb50e9608bc585895f083614443c4895712b21be4146895d0d96248c07387970f0219e45d88cc907b61f743438d43176a256c63c8275019e00c2035c077001625544ab800712b223a4475800112ba01ac35f8231090501ae475804f00ee002c4af841b0a2207d43c4803b051a09e40d481ab068a255c00389590df2248c4ae81cb0d960ca4468805105be0b6c16a85070102027c0c888cf036211ac1cc85b1106604ca028c95f0a2211641da82f3026e1ff201dc955009e0d14153804f03ea0a3413c81a903560d1403b800b0002257401d86ca809f256c699807719e2257c3a28c65000e255c0158ae516c625644888acf005e248c3608955024a27345a8823d173a2ec41498567056e183433281ff000232d43a5836b04822cbc66483fd0cf20f6c146895d0f5e1d540fa86cb01ce1e5c3ee8687176a1d646a18724808f257c0d2817a807725741948515012202ec1fa80470cc200ec1d6818b025218942758072808302ec054401b96a2080c5ce8b630e3a1d444ab84e7047a021c1818ace800f00044ae8b3506fa01b40dc89548003256c4aa895f00020c7424b84d706e6112c50184b909661e8c3d0842513be255c061809712461be4052800719660dc419484171126141c0d3809f087e120a003c0c312be000418e84d7084a280c4ef84e916a2097c58683db1a66010408f8007054614d40f788fb00da019c0dc400780ee33c466485d1003a00ac5ce8b5104be0ab425b8b6306d612ec63286f7003608d4381867900a206c43d187a1014a255c06186f9124631e418e8bb10ace2b940ee808713b202ac3ee8687176a01ac03b8cf100562b940ee84bb18ca31e44ec8bb1173a021c05587dd0d0e2e5c06184b90966027c00383ff080e157c027406b84ce01e409d404180021e8c3d0842513be0c742e88a03051a07d44af802b07e2255c28884d719922e742748b5104be0ab458684b716c60dac25d8c650dee1094565844b097212cc63c8a6f07b634cc03b8cf1005e2b940ee871d161627643a887030cf201040118b9b05d21ddc52f835308a61f74097836102a21a1c1a08bb51452013c1518535023601fc123808504310106699807719e2257c25d8c6500562e745a8825f055a2c3425b8b6306d61bdc57281dd16161c0c33c802f0e3a1d444ec80a512ae030c37c8923051a14441ed84d703ea176c50c8bb1010e139c05587dd0d0e2ed4020809f00d6089c467816b014d01064af80c3097631941ed8d3300820ffc4c28407013a0a7c090840e813b257c25c84b300560a340fa842516ae20b42cc825100da1ad4114404184ea144414681f50056176c5d8895700ee33c402080c300560a34106826b023a045a020cbdd019e010204bc0c312be10944ac82a30a6a046c0f7806d0372027411d861c80f31d94411404f9762021c27382750c52010666886690c3e170406c8d591a8616b2000c95b1352319457285730f9e2d8c338802b173a12dc0008bdd0b8e07d44aa828b16a202f4242895f051a1bac2888cc908162ec404386950dee2c2c06183450552255c07283db1a66174403b886119e2109426b804103622e642b78679009e2e642e88c6500ee33c40fa825700d623142678151040a14b41a087dd14de1a1c18a8bb50a0e32cc3148cd10cd2187c2e080d91ab216fc30484e4809f132406e885d0de62a6c0c882df020204cc08c80da8083013c26b89a918ca2b942b987cf16c619c40158b9d096e00045ee85c703ea25541458b51017a12142058bb1010e2564491895f051a1bac0d5851103521a5437b8b0b01860d14154895701ca0f6c699807710c233c403c88eb11c21b0c3628859117a135404b84d510c22554061801b003a007c08f8051000e145c04f8333101a0bb43b2835102da181402081330bc61dcc2f240978e0a028404b811d00d6145c19981950ef2107c222409792aa257c0618001068a102c050895912460aa42b989570992025c4aa80010816256436189a90d8a01dc47588bd10c2216447688e101860d14154828d0ae6255c0fa802b01ca257c28884250dc21ffc4038479014a06142c2828704fe089442e87af138d025e1ca80970c7e1e4204bc2a9012d013e26b895f051a25540fa80010dd606a401589a910c21094114804f011602140a688930c0a01b4167843905d629bc0c882df06a60dbc3e540dd86820c6433640a192b2248c15481b30a02172426482ed012f04641ca40799992256449185d110c2319446880e712e606542b78c790ef219e413a8133107e16c40bc87dd013e13543438bb5000e) (ReplayFast.packedGroup 6 0x1bc65a8c7900562e74572857d055a0bfc0c78c65008217ac5678053096e1bdc0bb84d9005a33c448f80af12be05b42a384131992255402d84d5080e0ffc003804102ee1364057815912be027c2aa880b05da0ae40bf865b04660994040400791f6047c08e83010f76001c22d8b55168e08d423d870316a212e410d8133091a157c1fd82d280b7049c4ae806f12aa016c020817709b2247c4af8413015e0444454826d013e047c18085550e810106057895f02ee00ac0b6854712aa0a9404185ff09aa256c26e812700b625742e1809100de0a3406180db00d20c741e88605115e01020c7c95f0a86104c25d895b09ba12ba0c6c0b50eb9046641f81168003000408c401b8002006a037c00100dd06160008792807f000401f40e180020382095c001025502be00080ae8073000401c40ef800203ba069c00101a501ee000807a8307000434b40a58002029204ec001013905ee000838282b300040ac41798002186a075c00101d50206000808080f3000403c4073800201ca036c00100d905de000838e82e70004162406b800201aa028c00100a105b60008a7882af000430c413b8002214a03fc27513b2332403f80e882532574659874b029503a666480e8822f102408d4103973a156c0ab862881d318bc21187dc81a31c0c1fe87bb0e96232c17d40c198f218c2053c3c107f9025e58687cf04be2b8c1458b5080ff2e743138275012a07e4094407785561702023c0c10cf900064d480971966257414680770056257c6998b9d19e23194023807f17ba07d4664818f0ba22d44053825f17620ab403184c101a22c3425b8d430b8e0f6c00040d18e8e14e2053c0a712bd01fe4af809712ba00ac4ad8127139a01fc57281dc80ff01dc0158b9d012e25744ad812716c60dac63282b712be27345a8825f161a12dc37b80470ba233246598cf1161604ec0b64047812e2574015895f12aa2b94081895b024e255c5b185f901d2257c4aa8ae50206256c0fa841b0056144403f8747012e257409389570bf21f3c5b18b9d139a2d4438e8751022e011c11582a301a1011e03b895515ca040c04b895d12b6049c5b1895f139a00ac6328c7903ba276402340e9959e01944e68b5081a308cc06880e911f5040e0158b9d17ba272c3b680e681ff03fc08140c980562e74064416f874e32ca0b6c95f1a661d1433c8c650e9203720b3cbb112b22d8c4ab860d15de168457d41659a66257c0aac61f1796059c05440bf973a189c0aa40478056332404b8cb3176233c42e88ae518f22e741b58c65056e127425b86f70ace34cc17087030cf2037434387dd14be2874327827512b602fc0238804812f257c048895b09ae07d404b837d06f604542b841578c9e126a033cb510e3a2ec45ce84cf00cd052e2e88a5482771d2c3c04139907e1022025c04b0ec504de2e88780823f047c4aa41338d0e160406e4129907e18ba090c10519e10376699895f1a860f6c06e411b996a33241fe411992ae2d8c0528346822f25645d9802f145a113427340c996a210b418680c8822b0a3406d411386ea0822081c7590f2e18aa080c4d50c4503fe15984ec817f139c033c02f145901964aa8ae5024a08f2020c95d012202fc033806500810376396869d015103262b3843a808301041d6407d8192005403e40cd80260332054c0dd0152166a07ec40312b50006000829a81eb00ac14240f18296256a06fc1df01bd03b6146867e807f00fc4ad40e192b2040c4b040db80560802050c0770141035601580f481a300ac33d40bd83e6038204dc02b0925015602a895a812b05944ad408f811e256a031c1d10c9901860158b9d056a0ab202ecb9d0425016625b822f06cd000e030806312f2256c1bf80bd14f20dfc05e87930a52016404a8c7916a2097c58689570bf20dfc05e837512ba09543c98529173a17140688c650eaa018c32e895508062d8c02c8061060a135c16c8a6f00ba0a1c3ac80d50006026a06acd4319920dd4659895d0ba20dac15b84b70dee0bc4381895f07b60dfc4aa81251a662b3c1868751048a276452f87dd0d461cb42cd86b901aa17044f3875b19a218a413a8ae504b9034605e806306fe0dd44ae80d101b502f64aa840b17ba34cc4af8375196625741bf80631a860f6c3cc874516a233242e88c6516c600ac5ce836b09820adc12f8b0d096e171c58587031762159c63c89d9078204ac57280bd0e3a0552073cb510179037e5b189570a82078206ec0d50d71036e1c780af024e255c1f38a790c3214a41468955014a011206cc8930d79035635380010cc5006e00d896080df01bc4b040af92462582054c0010b49029e00083e0814b24444b040a183d6258204ec4f512c1026e4878960812f00041f6408186ba258203fc0010c9501e647e896080e7240c4b0406d91b22582035c93512c101464978960809f2554151876a8077256c26b853b05d202bc1a940318056257c0f98134801702ec3da400192aa1db4000400792be12cc5aa40018e8e257c0278511051a07d420d8279068a001c0d3889300da140c000809b0a6225744aa809103960b5414f83af00a20bcc09b882c800f013c1a2895f0a2201dc14681f50016106c00384b3097200c40368503000214444ae80910d960b541d78139026e0bca018c95f000e12cc02781f5051a09e40d481ab00ee002c1a285111126)))) (q (q (ReplayFast.packedGroup 6 0x7cc0f883e30642173421b805d03a900fe678803f007a256a01fc01f00562e745b1836b09820adc66481b717622d4412f8167161a171c2b38b0b01a2006c3a5803e80bb13444ad404f83e607c4027805b8c0a256a027c00b003e1eec6648bdd00561f7c0db8b9d16c60adc3f8895d016a2d4412f81670b8e319465a801f17622c342b3801b0e961f741b584c1161603440f88091009e257416683e306560ecc2138634809f33c434385dd1736010663c82750c5233443348164807f1eec664803b8fba04ca01bc68712b634c413984d706a611746a18d5300f5002e015803b06720cf4192832f006e25741fa809101860a344af85250ce6072c2e6800b12ba0fd44af85cd0002030c1468109000a11542f9835303e6128c13c400b860213ac00583ab077601d43f8805f0186256c1a988fb09b613442cb403b92ba0fd4048828d0186023437e84ea806f00cc4ad40178026005c0f880d8805b030c153827a803700045ee8bb101922562003c07f026500064af895b0056000414b806902da001c4ac8143165600b400d88e7062a191c302891f03da021408084f6805b135c18d8198800f104c00084bd00d205dc0b680af02ae14a422b802b01ae04c4227895b000e2d8c00d88e706122554572891f0bd631941808acf104e0b040e78cb3005a00fc0188604805b2e7415b849d096e04842e3805901be1d2c09b805a8037104c00084bd12b61f02000c95500d2001c5b1802b173a0dac15b8b5104be255c2fc8afb096e006c4ac800100ba09043848037005a05b44ad8745007617fc1f18cb318ca2ec42b38a2d18f227640558137014a2b3c1ed8d431a6604940958ae500ca09d4081403b800e255c016816d00362564034895b0e8a319463c818500f201cc0528acf02ee1cac2fc8b5100562d8c01d4037800e255c016816d003625644ad874518ca01a463c818500f201cc0528acf02ee1cac01585f916a22d8c01b803b90fa0cec4aa8ae500ca049413a803a806f01a400389570cba00b40b6801b12b2256c20988e709ae12bc42e81850a521d1c0bb8787014a00ac14687550bfe1abc3d087a302e20dcc13889550e9a000c2b881a7010a1b3c1ec8229006e05441a087048077001c4ab85f900562e745b182b716a2097c57d84b700362564000805d18f200b40b6895b0e8a31944ec836b04821c24034818500e605dc39580790c7a046441f841311ce135c25780a5159e2ec41ed8d431a6603bc0958cf10c5214344208cb300821ac43e882610935006e00d8b2b12b5006e146801b12b605a40f484d700d2218401d8413005a001c4ab865d005605b427b85db0126022c2948637098a0644091881d0ee606d429e80b301d5006e034803b196600ac2268b9d000e2d8c15b8b5104be255c2fc8afb096e0dac6788c79199217444aa8ae5024a077400d82410e121bbc385806e807725540e5802b0a4a02440b6802d0486013c0f480d50e8e0a3403486d50bfe0c744ad803b0202176a027c04f12b501be078805b829604ca022c05502921dc439a84e500ee02a2016c00716c600ac5ce836b056e2d4412f89570bf22bec25b830d00ba09040a38b2f12aa17ac0168cf1123e01a4146805b000e255c2fc802b173a2d8c15b8b5104be2bec25b830d00ba25540a385eb123e0114037828d00d2020c659815f029501be632871e808b256c003802b173a051c4ab85f916c60adc5a8825f15f612dc186805d06d609045978081051a104c4aa812515ca17ac567891f011e057c65980910a4a01146328485107e193c24d8bb3176201bc04d853b01e9023e0a5806880b7016c0418cb302be04dc099405b80d21744632848518f2016c66480f08107104c2928044810301a42d580c10102045c0a5805b805a016a040c15d12b501161fa804480d325744aa8069000e2d8c572849d0d2a19c44ab85f9025a2d4438e852f12b200ac0ee8241024a02945678b9d04ba2cbc1468bb1012232d44ad8c7900de1d1c377811b07b6350c5678b9d04ba34cc6648cb512ba1d14632827501d2040c0998cd119e2060c1f180370f75013e4aa80c5165605a4201804f032101a64ae8525012201a40a68263025a001c4ab865d02da104c23e81d9030e02044ad813b0db21882040c95d0a4a024403481e913ad01a6226800716c62b9433889570bf212740968b510e3a14bc664869512aa04944ae8525196a00ac0ee801b04822cbc034870302360f1c4ad80810e9501a6034844d025a001c4ab85f912aa0494572802b00360774052828d12ba024465a8c790dde256c63c8b2b0e8e0c0408381cd18ca33c413a805280d311340038b6315ca19c44ab85f9093a04b45a8871d0a5e1a544aa8125196a2044120802b00362cbc0af811b000e255c09680690056255439b8cc90cba257414681e9027a05440418cf102661f743cb868b030d020e4ae8163022606e2040c2dd18c901a60038b6315ca127434a867112ae17e40968b510e3a14bc4088241176625540928cb5159e0b1c597802b0a6e057c08d8ae5000e2d8c4aa8125025a2d444ab85f9159e0b1c699895d012232d44ad8c79165618c4047830101d21a8c0348081051a1fbc08383c281033324668844901b901a6062805b99e204ca029c0e90265001e003895912aa0a340d080c30aad010665a86430fd61f82003c0410b5e1c644ad812712ba) (q (ReplayFast.packedGroup 6 0x8a404f896b04b2233a011cb5119662d8c632802b173a00bc5d889590dba2f2457280870e3a133c05f86b1004500265d8802b173a2d4412f8b0d0ace32cc6328b63056e18342e389d90782052c2e88cc912ae256405788cf05ae203c309881705f6002413a8629003d009e00b816c804733440a9810b02c9006e015828d06d20db45cd8b4708be14fc18086da801b0014003800b003600344ad8c79062e06a40a08cb316a2097c5868b6300022f74632802b173a0dac15b860d0dee171c5858bb10ace27641e081371a66257c0178ae50e3a350c05f83db0255006e4af800b000e00042f0841d00562e745b1836b18ca0adc002800b000e00345a8825f161a183437b800117ba171c58580c304f60a7c4ac85e10006033400b8321005a2ec42b38d3312be12cc4ad8c79080605044ec86e919660f040e2813705f609d4664814b0ba21a8c00d8857003f33443ad80dc803700045ee802b15ca019a006c95f0016001c4ab80c300560a344ac80af032e028425e814f02ae05e4294842b0062035c227841d0fe21b340a2804b02d6010c07081bb013e03f40144007801a001400585d1000d00466648cb302521c0c099400780022f74632802b173a2d8c1b584c1056e0a4c30685c7161633c45d8895918f2003c5a8801f01920c342428cc9005600bc0788006801f00040cb818c801b00043ef400b92b606ac007800d00210016061828d12ba024400283010422002a00acbb103ad002e00080c30036002c0d580c30002003400d895b002328144af400b802a256c01580010fbe02d45ee800b18ca2e745b1836b09822ec40028b5104be083c2e38b0b002232d463c800117ba33245d8802b173a00bc5b18b5104be2bec2b38c65041e171c4ec80a719e22b9404380e70e3a001a00ac7f1031600045ee802b173a1f7c5b182b7012e18342e380110029007e0158b9d17620ef200dc28d03e206a413c40118002005c00d801100bd006e002830112ba02441f180ed0002005c00d801f001a009c06c8959035602bc4ad840309ae0d241768047013e2b9c40588450139007e1f180910186062c195869f017a043c1eb401b81e600045ee801b12ba257c0e5828d0056024406d8525063a332400283010016319465a80c3173a00bc5d88cf110b2256c63c84d515ca02b418d83150c0a15f43e78b630fe204d41568059045209f45a8818103ba021c14f82a70e3a071c13a807f08be033c1fe86870bba33440b280ff09a5006e4ae828d005602444af80db173a000401c8bdd16c60adc07982930c1a171c02d801580022f740058c6500562e745b1836b09822c2c4ae895f039614940488cb501860a34006801503e604d434f822916a20a7c153845f055e31e400d827502f9006e66483fd19e2014a00cc0b5013100165cd801f00163194015895d012232d45ce8bb119921eec01d803f19e200045ee800503e206a408a806101ee34c417f84c10526159c30685c71616034463c89d914be1f743438044800b007c3dd8cc9196a002c6328b9b007600fc002819716a206845b1800117ba06dc0158b9d056e097c0b385c7055e1f74011836b098208d43818cf10d0e177400d8040800b257c4ad80050032062c01e80050032062c172860512ba072c005801f0f7600040168bdd19922e6c0db8c65196a00ac5ce8bb116a2097c1568c7900ae1f7452f89d90b8e2bbc0b3821f079d015e6648cb5003e1eec0058c65004600ec01f8b5100022f745d8825f00c6130411a870319e21a1c2ee80010186217c005801f0f7600ec01f8cc91a662d8c00d8cf11736319465a8c7904ea18a4668866902a90116011801f0172350c03d403d92ba1f5200cc95d00561494005801f0f7600ec01f800117ba33c46648b9b036e319465a8b9d005e2ec40f9813500c203dc5a882ff16c6097c2608afb02ce159c2e3801b161603443a587dd0d0e1774020400592ba015c4af800d0022002c00f87bb007600fc0bd838b03ce00040168bdd19e233245cd802318ca32d44ae80c300562e745d881cb09320b6c01e895d05b6072c011800d0022007c01d803f02f60e2400c80a30716079c000802d00560244061812f071a0ee41df800500ca05d4259827b054a01a411081e500ba0d2a01ec5cd07de256c63c803d16a2097c03182ad098210b411a860d0e06171c4ec8a5f0fba1a1c2ee806f0abe011442f405792be149432b812f0212256c18d8057069d01160008bdd16a22ec40eb82fb04ea00ac5ce825f055a10b430685c713b2297c3ee8687077a133c358804480df007c061817509660d8c24884d104f60d2c15281e480d32564057809d08a90196061828d12d6056c14f80f9004e103a01fc95d12b202bc1f1806503e207cc04e895f03960b6c2e6855107720efc00280030656115444984b3000200fa032c0c3051a000400b82790356017e027895a807f038c01685968077007c0058c650f7600fc01d404f92ba0c5c0a0403b999206dc00f8cb512ba00ac5ce8bb112be08845a8825f00c60ab401d802b12ba0a344af813d02a2088416d809101b614940db8959015e0f8c04485510af2000c42280d90ca2203c38a872712ae17240b0403b99e2000401c8bdd16c6059c58684c10b8e159c58580d100361d2c01d403f82da030c02781ab04f60a7c01687df17ba002c6328cb512be00fc4ae82db0396) (ReplayFast.packedGroup 5 0x159c17d871e801733246a1857b01d21a1c05c807a8013001c015800f12ba148c28e8525012232d45d88b9d000a232c26380010fbe2d8c15b8aef17ba171c120870912b60c240198c7901860a3426b8ae50f9e159c17d86ef023600244ad84d7061200cc0f987f100160bac1968352801309f405b829f054e0d641a98cc905d600240098011053e1474291895b054e0d64184803309f20cc41ff839108c2043403e4011895e11741a5896b009e33c444787dd006d002634c80090315003e00087df12b600cc0028bdd0056232c5ce8bb1001e00441de84ce8023256c3a2800512b600045ee802b11962ec45ce8033001e1f7c5a8825f161a159c17d8c7916c60adc57785c70e16025431884c704821c2400e8021017234c46a1835f027200cc077812b19e2015400b8307196500260f881a9027d001e003800117ba2ec40158b9d000a232c2638021003a33242e8895f1a66002465989a918ca13046a1860b16a2097c1568aef0b8e1c24381800d19e2004400a82fa801b001400e8021093231e44ad800117ba00ac4658025173a00bc5d881050d762d445b1825f041e2bec2e3856713b20bec1e082750256033c1864007800e257a005c4d70162109c2574007800a0a34015895d012202ec0f8841303e6001c002828d0056024405d8413009a032c024814d031207cc449850b093e0edc175895a801300ac002828d012201340a680bb03e607c4209823f1126001e1a1895a800725640c58313000620e416482df10c2031a002c95b12be1d140058007000a002436b4005800a256a004c31f09fd00164af800108262f7400285d1199231e4003800b062e257c0068027028232cc061840310c200ac14c8d33173a2d8c15b895718ca0a344ac80af176200240fb839300da070c04b80e504fa159c3068059053e0a9c2e38703003627641e0814b0d462114038802305ae202c41282ed0a9e05ac31f81950362135c3e38b4880132f7400285d1199231e4003800b062e00340138141196600ac6998b9d16c60adc63280c312b22ec400480030fe203ec04b85670c1a01642e3870313b20f040a586a3176200ac5ce8567196631945b182b70c1a171c4ec83c102962d442e88cc9005e2b9438e80bf003d00265ee80070016257c0068027062e00ac14c895701860a344ac80af0e9a0f742ae8029000e002c18b800512be0034013814119661744664802b173a2d8c15b810516a2097c58680590e0634cc5d8856718f2319430685c713b20f040a586a30e9a0f74422805100d60a64061802f059e0c04004809f11f62b9414f82a70e3a10c405f8d43025500a63f8818b0d3e021403e829f054e))) (q (q (ReplayFast.packedGroup 3 0xa9c29189011a6200246328bb1173a232c2638bdd0982018457785c716160a9407d800f012e159c17d8485107e002a001c95b00022f74015800511962ec45ce8959015e001c29481f702ae00e45b182b715de171c0b9842b03e607c40048c650c0a00645a8825f161a159c17d84850686224c008874b002607c44ac80af000e14a40fb81f302e610ac1a181ab02ae181426b8a6f000a06d402781411096000c4af401399e2003c0038d330a5225640578005001231945d8802b173a232c263800117ba13040ab803916c60adc57785c71616008400e800a802332cc65a816f073620e2007cbb100562e745a8825f161a) (ReplayFast.packedGroup 2 0xbec3a581371a860032003c0070021002e0048c65176200ac5ce80051196131c0008bdd0982030c001806115de171c585828d04fa0a94153829f000e008400e800b18f2276407d800f12be34cc24c851b0a4224046a180d2802314944af400b800a007401080070056149428e800101860a34001827d053e)) (q (ReplayFast.packedGroup 1 0xf92001c9550012002c6788005000e34cc4af895d18ca2ec40158b9d1196131c0008bdd0982030c001806115de171c5858cb3051a09f415280970ace) (ReplayFast.packedGroup 0 0xc0030002))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 26, ReplayFast.get4 done.1 0] = [0x45008846000000020004000000004000880004000000820000010000000, 0x45008846000000020004000000004000880004000000820000020000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x45008846000000020004000000004000880004000000820000010000000, 0x45008846000000020004000000004000880004000000820000020000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 26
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x45008846000000020004000000004000880004000000820000010000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x45008846000000020004000000004000880004000000820000010000000 (by simp)
  refine peel_all [28, 53, 59, 86, 103, 107, 122, 158, 173, 205, 206, 210, 215, 219, 228, 230, 234] 0x45008846000000020004000000004000880004000000820000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j7.mp hpred)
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x45008846000000020004000000004000880004000000820000020000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x45008846000000020004000000004000880004000000820000020000000 (by simp)
  refine peel_all [29, 53, 59, 86, 103, 107, 122, 158, 173, 205, 206, 210, 215, 219, 228, 230, 234] 0x45008846000000020004000000004000880004000000820000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j7.mp hpred)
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
