import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6d66234)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd5da4346)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102145) (leaf 0x18620c21803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe37a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x126645488))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc5388f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xced96242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118629450))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc54831) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd9dac248)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5b8af) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1288a0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22e454889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xd259d338)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e2844f81f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd7da8248)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53837) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x72064)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10616d) (leaf 0x12689c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd0d9a244)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11519b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb0d5a2b2)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc48831) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43b875) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1e62dc59893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbdd742e6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x121892)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2bc5582f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12781e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c71867)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb4d62234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xed5d3254)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec5583b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124818)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107145) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5b036)) (.fork (leaf 0x17a2d459895) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x122814)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c457831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20238460881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d2394718c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0xe65c5250)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x123816)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1e22c456891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235462855)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5989b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e639471863)) (.fork (leaf 0x1b22644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xe45c1380)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd1d9c244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4d81f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xea5cd252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1e62ec59893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11d88a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x103153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcdd94242)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822c4578a9) (leaf 0x1458da))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x145683504))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xe25bd24e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a839) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ee3a473867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5d64234)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a532)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105145) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x146685286))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe35bf24e)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5a034)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xcf597242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822c457891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x19623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d452895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12a824)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd85a9248)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c124e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x73066)) (.fork (leaf 0x17a2e45a895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b23544c859)) (.fork (leaf 0x15e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd159b244)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4d897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb155b2b4)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x101153) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f23646b899)) (.fork (leaf 0x1962ac45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcd593242)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13583a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5388f) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12789e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5563234)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce38c63867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x124898)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x144858))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43a83d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5d03a)) (.fork (leaf 0x16a2cc52895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x122894)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c457891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35462855)) (.fork (leaf 0x106a0b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x121812)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5388)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d454839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x123896)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161fb)) (.fork (leaf 0x1622b448831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd95ab248)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e84c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689510))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x128820)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c336)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xce595242)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe75c738c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc6d8623e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xd5da4246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de39c718c7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6565234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150699530))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 45 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc64f389a3129e27fa1b4c66f06c10d9e3d68ad30f610d8e46788d103fd0d863de87b704050d2e23287bd0efd0d1e44c88a514710cf6424833c868b22344438a3886870b3415b834185260a540fe433f863a208419ec84d04050cee2e5833714560bfc1da838a80d301a431c43398aaa234429843378ba22adc2e5433581ba037c10043298fb61f7c0ff432785f22334514432580de273c512431f85ca2124421431d903a0734410431b85160a1c0fe43199d9a3b7211dc23b1a1d0c4611d8d0c861f08ec685430984763422183c23b1a0d032e0658c1c85fb032c60d42fb8196306217bc0cb182d0bd60658c148443088460742eb84423032174c22118150b9e1108c0885c30884603422384462fc216bc22317dd0ace1118bec8563088c5f542ad84462fa2155c255171d0aa612a8b8c853b09545c5428f84aa2e22146c23316d9091e1238b5c8503091c5ad424f849e2d3a12cc24f1699089e59f8259044e2cc213fc259165909d651589cb0e5a243a138c2c7056d09ae2e88aa50b9d09a62a785ce84bb174c29f859884b7146c28e8a3884af1c44490874284a3081c25287e7093d09160698a208477340c0008d0484572fcc2a38bf484472f941048be68443300c602811f8ab61574512811f1455087e5f98a6917e9087660f857b1841032e6088213182503065dc80c11775002e0058bcb17722eec10e800b04a609545e580cb16fe2e3c5d0800b179a2ea45d9421d9726298c5ca40cb97762ee45ba8a5716ed002e12d80cb04aa2e441298b8304a22dcc1238b630442087c111822b047608740058edb1db22bca005c00b1601087610e8b0e847708ec58c422b84562c9a111c223166d087e10f8b46844309145aa40cb84aa094c1198247049e2e945d38b93172a2e3c5bf8b8116ea2ddc5b78b5d169e032c1138221165e2cc45958b1f02062c72065cb3f16722cec065825684b72ea45db425984b22c6c1028b1c84b3088458f425789ea288212acb8504222e1a129c23304a22dc2119c25304aa08cc113822116822d0c59d8b2f16622cac58f8101163909561278b5084a7091c5af425184a2093c1228b5284a3091c5b0424f9692000c5a5424796ae081c5ac4245843e08cc5a2421f8446087c59a42238456088c592422b847608ac58b423b8476091476c8ed715e109160058afe847708745864233843e089c599421f8446087c59142238456088c58a422b845608cc76b8ed515dd08ce0058afc845708745854227843e0884590421f8446087c58942238446089c76a8ed315d9089e0058afa844708745844221843e2c4411082231da23b3c574422380162bda110c21d1609087e10f82211da63b44575422180162be210fcb07043b286c581400b942e2bd2004c009153a002a10dc0091536002a10cc0091532002a10bc009152e002a10ac009151a002a003c00914fe002a002c0051492001a109c005148e001a108c005148a001a001c0051486001a000c0011482000a104c001147e000a103c001147a000a102c0011476000a101ca1d143228d2100ca1b142e28ca0ffca19143a28c20feca17143628ba0fbc00b142a00220fac00b142600220f9c00b142200220f8c00b141e00220f5c00b141a00220f4c00b141600220f3c00b141200220f2ca050015078e4fe800a83c327ec00541df93f2002a0eec9e10015076e4b5800a83b325a400541d792ce002a0eac741000d074e39f800683a31cf400341cf8e76001a0e6c739000d072e39b8006837b1cd400341bb8e66001a0d7c731000d06ae380800283531bfc00141a78dfa000a0d2c6fb0005068e37b8002833f1bb4005419d8dd6002a0cdc6e9001506662b88006832f15bc00341958ada001a0c9c56b000d06462b48006831f159c00341898aca001a0c3c563000d06162b080068307157c00341818a5a000a0bec52b000505e6294800282db1494001416b89a6001a0b3c4d1000d0596267800682c7133400341618996001a0a6c4c9000d052e26380068293131400341478986001a0a2c4c1000d04fe24c8002827b125c00141398922001a09ac48f000d04ce24680068257122c00341298912001a093c487000d049624280068247120c00341218902001a08dc47f000d044622c800282171154001410788a6000a081c45100050406227800281ff001c226800481fb001c225800481f7001c224800481d3001c223800481cf001c2228004819b001c2218004818f000c2208000818b000c21f8000817b000c21e80008163000c21d8000815f000c21c8000815b000c21b8000815310a400440a3884e0022050c41d0011027e12e8004812f0964002409384ae0012047c25500090226129800481030884000407f843e000203ec21d000101ee10d800080f3085c0044077842a002203ac213001101ce094800480c7049c0024061824a001202fc10300010176080800080b703fc00040598102001202bc07f0009015603e800480a701ec002405180f20012027c075000901060398004807b018c000403580be0002015c05b000100a60298004804f00ac000402580520002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6d60da8a24836f06dc51241b3836628920dcc1b914491a264768a288d0b23bc514467d843627fa33ac009140d19ce35a8a268c7318e4511467191ca28a2068c0d11441033e0678a208a1b14345104661840e127a288c5111441141e2838a208a1f143c51045098a122882323c6b7144d142e2858a2085671ac4513429d8d5a289a127c00908690236159808d17b22f6c5e88bcf1752287c0728bb9177e2eb41278b9301322e52046c29d1772191c50f8ba9175a093c5c9808d172912866e384a11b91195e51386af157e1aca32ac09d013607f2329c2d111160ae2328c72d06e5193e4f982b48bb731442ed8c5287df0fbc51440d581aa288222ec2050e9211e422e42698ba609a2326c33709e2175c101464b90c621a451c45898b122cf214ec29d178512b62568ea08c9312b474f4647853a2f122b5c56b16d1158e2b18b788c8b1c5444b881c8c6f0b44317c715104909f66bb827d1af118ae652866d194d18a61cc83b505da0e22313cdc7109e3722312c6db08de1742311c5e902fe080c00282008c4333a41198ce68c3f32cc65a8ca5194e326453e8c908c1b35dc3df8d788c03195c51245f7856a297415e45f18db61ab22dcc4df0d5916ce35f86ae876b257c1da8a2a8b6304741a845a786820faa2c8c4a7112e14be1b0852f0405163e4d1899f1471162e425884714710d36514823506b60cba154c4a9143e02ec52680b6851b289425d83ca84ab0eec097838c84a7118c3bd42338dbe289a111c4bb0a0d08862ac85c6843f049c09a8778819728a41798397065503061a68a2a817f081422e40a58fce1f8c0ff400b843e162c0658221048e300411182a9051a002c119825304aa2f845e78be317262ea405f8b93179e2d940528a1e817f2db45c080c1172a2e4c5e88bcf16ea2ddc05f84eb144103065c78b7d171a2e8c5d980c1178d0a361468b9d17522ec2154cba905522ecc5e4800b17c5162e10e8c2a843f30f461d858b043e30b22c5c24717fa0bac17e82d7843a30a2123c2d70b160a745e4824705522ed22c5cbdf053a2f0c5dc8bbb17ba2f445328bce853b091c5d48bb0849f089c5cc4247844e0a345cf4227853a162c2c78247049e1624113458f8ad62daa2c5c56316f5162659c847d167515ce67a800719ed15c669a80051a6d0b962b88a211c0a0b9470345719c0a22dc703456f8ade28a4739894b1ce115be738839b1ce515b675e821b1d7d0aae76280091d8d0aa61468ba30556158c1298b7e851b0aa42b6856b051915b62b18b7c8ad72d9451184a916cd15a6693872f1a5106c60d88a248acf288c4d385658a8a18e22b1cb7500e22dda2b0cd711b0a361c6bb8d791ad62a1c6b1455f84060844100455d8e2620922adc54f0b9906be51481cb035e2392297c70f0f0514b644a8893147114ae334866706c114a631f8a228a4f047c038865303610d9672b83651cb114962e584f10272080a28eca2911d62b3c47645059442052c0b3850889fb13a4338841089f718dc51144f18b8e06142e544e98cea19e41b044e78dc2154c2e344dd87620e2a1cec9b914450e461c8839d146d13661d081310705134e0458a2089a30d6c1ae8200899f0c3418581fc899b288428581470a0d132e4738a2887ef210c1fb88388993395c4928e58898f178c51c410f821e1002193c3270705131651283df07ae06c2261cca50392329a260c5f50be628e21f2c7fd07c912fe3a581fe897b24a451c44ad9d3626ac74e44ab944e1b5c30a86b28943217c42c8202893b1504478449b924e24ac51c402f805e287a24ccc5718d9125e4558884892b12bc32e44918e1e080a247c843155220f206bc0d71441123651385770d6d122e17f83b107011226396895d07e5121e17f848587660e02241c843155621020beca250dc212d430c842482db05f40b644818afa14ec298447f87022a3c1c2446b85da28a2234ce85042e3a1a1fbc14b07ed116e72b8e59125e24c4101443d8e5a272c21e40d99442082c06c445981b2288222bc2030e1e2092069ca2114aa034a22ac99315922662229c2b915120ad2038c071097a2882228cd9b1b5d113e70982151c2911267538448889b1984512444b8fde1fe415a442988523ac2224c4291d5d111e2ba8555078d11164e289bd1471110e48a8a2a88831434550850e831f16540c78592887f28ac4888ae7122910962128a24887b106c41c443b8e3e210221cc6030a6110de2bb86cd0baa173a219c5d50bb228e2218ce5706be3962217c7b3154a1ec2216c77b15ae1de2214ceab04323ab2213c61d0c3607fa212c9cd0ab2195a20dc7f70835108e3588ac90d6d107e2a981fe883b228c420416d82da164a20dc7f503fd10662e38abb0b9110463dc87bb1471103e0b382028817164c55d8590881326fc4e38a3888071c943d44401865e2a0c19843ff90822b7c41d43f783aa080a0e0cca50382329a1f9c7ab15ae1ea21f7c715134a239a1f4c58b0b1e09aa1f3c6db0d610f963fd81fe87c7086420f407180e212fc51243e185f209d21eec20306c21c7c3d843d994520cac199806306b608021eac3b3076a171a034c9a900d10f4623285d70b350f3641c81bd107d0f2e51289cf0cad0f1e104860b0a7214c21e2c11d06910f0e30583bf935226421dec5ed0be60cf21d1c5550b8d0de64208ad5107d0dce4e587dd1071) (ReplayFast.packedGroup 6 0x26dc32247f38d7e123204ac091012a07f202bc05700aa02e23f3c1ff0fae02fa3f1c5510cbd1ae635f85770d710e761fa839c81f304bc24240f781f203dc51b4699853a2af434c47d78b0616040ff47d38b0a0e0a38cc13103f91c1e38387190d611f464ab85d90b951f3e3d487ad037614923e6c57f0afa07fa3e5c463017d1f2610183610e421eca3e3ca290d0a1a2438885430405073e34481cf09951f1646188c503fd1f0e38586b08f83129c31e816b10411e9e35f857b0c8d1e8e1cb87848f27248449182028f230be417682ff14521e364d38990873b0e744c84765812a1d923c2c38314e60e2a3b9c6cf0d7a108a116c22d04491dbe0188095025a00b20b9c18d031607f20b8c17102e608023b3c3f507d50ff63b7877509950e761ce83fd14511d96019814100591d8e26b86608ec3232446581fe8ebb23243a9c7250d611d0e445881c8d8f289c2bb86bf0ce50dc61cb82ed09b9086e447821b0d8e0dc23a0ca1f0176294c05a46e380d602da184ce271bee0c2236fcdcd1bc11b666d18dbc8da7368c6db46d19afa364a365cd531acd15ce6a98d6c8ae315cc2b8462399563302310ccab198d16ce63f8c948b1331fc64d42f585ea31b210ec21d189115be6188c488adb087462145699862310a183c2e90dc635fa174c28f0c4235a2147c569051e0ba41838d188ad315a46aa428f8ada0a3c36f8cd88adb157c36c8cc28abf12b43698cac895b12043688c96890312043658c8089030bd42c48c6e85eb0b8417a8c5885c308741708c44843b0ab410e8c32850b289c0a185b285070a143e287cb0506157a21cc5e102f6188a210ca270b061b6c26d86ac882f160446282090aaa14f421c427f8412232c30d84808487105c121424188420902113c227177e09fc2b78bd6855b089c156856d178111a623484ac8ad715ac25646e788d21b9a39fc56b0dcd1cf672a8e648e77394c73247399caa398a39bce531cc51cd67178e428e6738bc72047319bda0c4238ecdc51bb51c166e18dda8e0737146ec47019b86376237fcd9b1b611bf66ce8dae8df735cc6c446f99aea362237bcd751b151bd61828d5e8477333411d46f3999e08ea378cca3196d1bbe6518cb88ddb31d4645400b80163192375c00b18c5089e375822717351bae5cb8bae85573ad415542fd9d660aaa175ceb51d710b5e7598eb8811b02346264281811a312a005c08d0016313a123c2811869023637582d705fa0bac046824717fd1bae1408c388dd30a0461b42ab9d6e0aaa214cea9085112b674c84ac8dcf3a5c25646499d2a1922372ce930c9111a673784688ad739b423445639cd615aa227ce690ac50c467008310861f37f418742e59bf6113c1728e0c889f113c70d46e39aca18862b48d50860b348c18242fb9a3e0bea17bcd1b05ed15c668b82e88ad30c1c31085711a2a15a469545718ae234e2310cd431a8908ee671823a85cf337c17342b199b60ac22b9ccd7051d0c1e36f83070ae633543108cea8ae715cc67c46df997e1b6665486d399261b4663e86cb98d6162662a82f598820b8610e8c2e855b2f5413f421d8ade087417a82e117ee2f4c156421d843a308a2b7cbbd0adb2e5c5d542599656096218ccb2904b10aae18c82ab0ada3b0a155c2ab1d950c6618c856f0ada3b022b7c2ab1d9111a62348e830ade39e2234c4691d1915ae2b58e810ade39da2b5c4691d15158e2b18e7f0ade39d22b1c4691d110c4618882e51c210c462278e1e861f0c3c1728e0e861f113c70e430986120b947054309889e3862182c305061215a469943098ae23502182cd431a990bee17d83050ad234c2182c5711a7d0bee6a18d4a85ef0bdc17d85691a5d0bee2b88d3c85ef350c6a442e985d20bdc2b48d2c85ef15c469d42e99a86351a11dc23b05d2188467942e98ae63402173c31105ce188467842e78ae633fa158c30f0562188467742b18ae633f2147c309051e1884676428f8ae633ea140c28105f602345fd82e885030874613427f84fe0bdc17382b117f109fe10e8c2484b30a3c2b1856b0502096413f858885f30c1451582f9118e28a2362ce7b076a39f235bc8cb0a7a182c29844c79096211c263833c820b082409d811902091ad6000874f0e4e1c0a31bc2c90c6d128e16489a50c6d127e10384a3093d19e6430855c8ab7174c2ad45b9944e1b6c2dc4065840e02140378064821f28a41ae810e8c83272c51589cf13a20f1451243e185da0f8212bc00504ad10d64d388c913210ce6104833884a31384302825080130edc00482dd086918fe5118641154e18fa26ac4a7042219e443484d481a7034c06b4401880228a2223c8d1088d108e2118a26810708440414349869228aa32fc65f1449196e32d8a248c7b18f4511463b8c76288a32ec65d1449196632c8a248d67001c37946b180021c0a357c21712d91aae4748a288d53244451546a7923228aa351c9131455086610c89e48d4300143a1469d921e28aa34dc917145510ae10d842a816f02dc50f46998d66289a34bc6af144d089600082248927000c2494215842a22fa195c32b14511a4610481048d17081c03240bb8176287a059c0b3143d02d605a8a1e817302e450f402d840a00b2199c33314510cbe1978a28865b0cb45144331866228a21a9c35314550d461a88a2a869f0d3c51543c9842e0f22298c2090a61))) (q (ReplayFast.packedGroup 6 0x19cc30a81b5944a06e452a81b494e713944bc80b694e31d2c3e142d3943e00e416980b88e571cac1a44a6b944e181c35f865694d301c406b4a3f944e08cc1058a3f0d3109d64ae8274946b28d45134a0f941e288a532c5770b31298e4608a5f9396266a4bcc4df12f2287a51ac6d50d8d283e3038566809f091402780ce88af18346c041d18f06115c0e8820282ff25543f7899480a702cc02980b482f73144629817b02fe0802285c47b0a1527de07080e3146d1ae636d86b8855b089c1568a071771274618d88ea92b7136c2bf84770f9524ee4ae83a313ee0fca46ac2330daa06e21f3c4df07cd1cf64ab87bb12d51b1639e86c513a11cf651486c51ca21cf451a88d48e631b144ad46e98d8a23522b5c6c50ad515c649d87308613283c49d8308889f1b1422742e592760b92115c22b0dd10a3e498857084b308ac4988259051e35b217bc93105ed157e11582590abe331a17dc93105f51bd649886f4850308ac14042478456091a10ec25904560872046c22b01190ba6115893104b20ba2256c22b04b212b2183c259045624c41838d928adb0964115856c94bb0964115855f19810bd6115825905e90b86115825905c10ab611582590559089e1158259044d120611582590902326a376c00b0dd91cfe362873e88d31b1423446e78d8a1b9a2b1c6c50ac51cd650787348e67283c399430f92760c3a188c93b1bde0c4252dca0f1c55093e5078e2c841f104c1d782e3041e093a2f8c5f1144d295e1768a2a94a707fc3f587091039292e30f8c79190519de33d86770405257e4af8380816f02e452580b6949b1c9c4b74a49903e2b2c41047eb8fd21fac0ff4a47939a27b64d289ec948b166c559859494870eec0a08380948311ec4ae87a8895312a45114a3f8c2a289251ec4b310791ab651289cd0ab2197a255ca270c2a289c25586d7157a1ab251dc2030e360fda506c761141a07fa51ace5f1cc213247238e4a9467395c49f8e589463096411582e10bb61262517c38315260e12516c8a3110928761d0812f070d286e13e8d6b1a9e355a32cc6591582180250cc8b3057928563a2874903fd284e492836f1455284635f8a22941b28a44d2870d09951bae45988a308a5002e11586eb142230fc0bb8a0d00152846140800a82ef05dc6164a0f9c420be4711422b8456288a506c2470119282e1d8838c854f0ec41a442a3854e0a8c059493f927e24f41014a098f5e13c41b04a0797a203945e74a0594521c443c181d30ce1280e16482be940304f408181fe912322445124049809200c6018802c9153048c09985088a1b14340908506895f289425788a893ff288c33385430a5127f6396891a9297252c1cd440b92921514205439b873628a24fdc23113f1064631c81910c7927e6126822493ef1c9c0ff451787da0faa28ac5170a2a28e24fac399070523a61b088e9040527c62e9854d04d5247e1b0891e93db23044c9491992321e0a4f3c7bd12a1279620683ea93c7174c29f825d153e166a4f0c38f146d277e0a481650a1127762e9820291fb20e447e88430296080a4e9c9cf097620e24b3c4a512cd2746728873d11aa271672f8e6108623914725414d829a051428449c19c96396a31dca230cd2129c24a452b87f610aa24aca230c762ac431e4319944a0d842958494844f2ea411342598632119c12c49bd86c222da4dccd571ad505de628817718a526be25b81fe935728ac0608a8506a1268e42684b1107d267e71c8e4a847f1c5c50b823e922708842ac8912931331442f48c52930731ec641497981be28820b0c16b02c220824bbc65d030e18020b1c82502c620724b7c7090d611e863d0895712db162c421408380da020a4b5c7ad15a21eba4b4c4710f5925462328951116d259e29c81fe92c331442f08c5292b728ac72384310e6e393c72f88d492ab272c20a8a2a927737c444b8df29263344438b8d1291a70d64469492f9086052c41c492d8e2a23c2495cca50cee329a299c5330a61249e4e784bb051a061c32e49138246173a332c6651225247e101852f0e1e246654f87808fc711ec51041e3944a199c3f1419d833a078c51c4917895202ca077cbd1179e03bc07a8200922b14c40ff4193832614a2422c203067a1c7c42249138cd628e2488cdbf1ba9243e6ea8de8920712e40ff48ff87620e2a093c1270236142247ec71f108607443d948ed91da23ce19e883e91df0d84101871f0f6523b655584b3111923ae16482b691d31c443bf41298b2604a42cc48e792920d2a472cab10b29237e71e8e4f1cbd236e16f85f691ab1cfc2b184290dca0b5c22482fc91a70d5c51b48cd824a04d428448c784ee17da45fc669040522f608f83489177039435948b99906326245bc77d15961dfa45ac4a50cc122b623d8488881f288425d883f079a103c28648a98cd21972450c4a7104d22760c1863e9137118c0ff48998e3e080a448c66909661972444ca2111622222446c33d04061c7c4214889944212ec23d8506910f132c0c9868490f711943be81390b2921e623080be90e728942a686670cbd21be0cc81890cbd21ae2888aa90a15115e3bd812b0f050cfe19f833d094e115a433c33d04061c3c411485b87320e0a429c39904a90eb61d6838f071520ce101833d094e208a401ca250ab212ec4eb8600900318e40b085288f8f28a43c987c68ffb) (q (ReplayFast.packedGroup 6 0x1d440ff4b6f868a20925b6ca2912421a1238cc1370e311a8e311828e83a711e43d741bb8376074c3514b6b994a07146534a95838e31e46538c83152906f60de81d50d452da65648a2696cf28ac39186a303aa123a5b2cbd1179e148c2908a3896c70b7c04582b885c32d745108bbb140e0b821c2c94b07092d8617987a28fe307fc3f886b096bf0a5c15a42ad855a2d765c9809917292d6e6428c99165118263048a2696b311ec45887b496af276c6b74b558592022c15d46058c0618140ff4b5385720ad444b87f910492d46445882495ab0e841c2469b867a20a4418850c85070a0c217444388862b5434d4b4f827605041a04b4d85b20b1415c4b4b826e04c41a04803944a1b8440142cb85860b2a5a4ca270c0e195a5a3c2b1195e33125a2c9dd1c712d0e084832a85631cd4158428f8e6a0a3a173c73505cd1bce39a86f284771cd411d42e98e6a0ba2183c735060d2d064d4881c967f0274023802c967b22ac3e74b3b943e00dc3a04b398aa61ada1aac11d06a9237e4d487dd13251bf61dd847e8dd3355c6b885610dee366437e8dab0e0236fc0968dd50e6e2b3c46f86e8877f1f941df4b3793e61fbc4c74983996615e43158982939318544f789c913292cd61b0852f08ca22da509c36d1426080255cc473157119de33b8a229667275c25c883a9663153c2ee85ce965f1c7c4248482965b24ac5114b2b88f61b6c2784b29996231e42d94931942624c2554c12915521662444c8890dc22882407c80f1016132a593ca2b0d3a2b8c35447f38bf2289c36a8a35155e1fca592c01700220d02591c9a514c51aae3558a6f09152c8611983ca963f166c58eca9f0b31151e2a38a22963703a407e88669633288c252860f0c712c5e4d1888c94ff1af43618a388f1311cc2eb85ca8a4b1e24292493186da29fa1bcc33d126212cc1bc406380c60cca58ac4b70a0d0a9e1538a2a961702bc05e85750a76154c5854a5593e62952528c06d14a12c4e364867296231aec3668672961f155c29843c194560f041e24b0d8e1e2184411473599a61b24668408d8e6a023453b8c46811b023462f4a7798a2314c53b8c3e96171d8448a4b09851223aa583ca290a8a1c5447fc67115c6132a28cc5190a3e080a124c24904490f16515840d07891aae17f88fe809304dc024468994521aac56686888c1318245114ad989ae136c0ff483b90722b6441d487f90fe0ada582c9dd0c4e374253ec5d30a821662235ca2b134a11aa498c33d04061ffe391884285970b2c51b46f18ffe132a377c6f10dde32946538c9d192229f464748859452269c265473391161f9444245719446269c400424f8ae2093a188c311049d0bde188873285630ac417b42818502317a39ac08d18c1093e1278734860b093c71f42e585ca37346f342fb85f624c41828d6094b70bec6ae49db85f6356a172c2e514b50c3e6f5830e882b276c20a8a248d931b245114abd81ce2af2041c02101052c0e50f80df010a02e2506ca0d14511f063e08a2293f70a1c4fd499b8fba266a0bfc40d02fd2c0630384348093021c024496592ca257452b838a949b1d145264927924e289257fc7f3144d1d763fa875c8ec7181425287628ee71dcc5134afd876a0e2a22eca2b081a16c2018c04700610dae231845c86cb395c72c836506d51a6634c8a26942f180c29c857d0a6108f638b8a17047915be115856e8dc71b8c50f4afb944201b406a4af9841207f232cc65914492bde4588a2095eb26a44ca4af3939e2652578c30115df0c0c0fe4aed8c0e2642575c5390c712ba63b0899295c31cb45154add8fba272c4f64adb872e0e0a569c30113f12b3e6f4830e958f11ec2e34ac5865207fc0d28842957b2af45144ac18fba273c41f4abd8f26150c3554abb8a7a14c255cc5d70b992ade4da867c8ba304cc09085d0933726a42ff899a81e7288c0798638949f0b7c15f40998132287a06bca2101aa293c06b412d8ae21cca018c087025a00c2559c4c91455294651080d514a21162558cdd113bb296c6f282e48c27175c4ee46118c2618440ff4aa9832e080a550c021003e03bc50f4a879b7e243e487830e88b710c422d8a2a8dbf35dc5438d7886131b7c1844a9d944e15dc36a8672897f1d3425f4a9b944222ac283465b8cba2ad432d49bb9376288a54cca2b06ba045c4d540b7816e287a079cac109f503b646980ed01e6134254bca25191e18ac54acc99195d0ab650f8ba90559237e12788de8383130c0e08a3681070cd404143498692024c1a84a93945215042654619944a14344bb840e8797289425c861907951fc63f687f103fd278651389f303fe109c270829c8c3f0e544f04579996a187c6478c9888831104510436b86d628da22ec57908b90f9e1f38a269523329433b8ca694bf0d8c52f4a8f909e0f8a042c085010e07f2546cde91c9e0c3c545c24f1c79251e36089470cf9249651583b306a10db61b689251455296627184e103fd03460678a5901a12a26038883894f7289c2718a7a950b228c41c499b939e266a53dc0b1015a29ec5134a838dae1802351ca2b0d4e2adc3514045808a034a53fc93f0006080253dc6bf0f9a1a5a53cc6071352266a52ac615139a266a086c10d14461afc3038979935218e246ac1870b991ca639486b089cb269c4cd42d389ca25e4169472b8e521caa0dcca2711aa) (ReplayFast.packedGroup 6 0x1923d7c4730f5d21ce512854d0cce21ca450c84d1141305e1b088ef08e625aa555c195040524563eb8914889b2aac2264a718f8a29c40ff4c158ab2244c2e785dd0405304e4618ba6982317e445f863e84431f5c11081fe981f1b243a8468383221a0c340826a844311e436a8220981b138c2708a590f8a302e3868728981317e445f864289fb065419e42fd9456272c27e42d785ae0bf2593ca2b0ab22c9a3a8ca270bf21b54323460f93e61d443a7855e82f705ec3074a978242080a439c44d155621ca2efca97178114665e88519179d17762ee85df1471301e5688a3c980b089c2b44bc79ade1ff66c28b52858f0b1c15e40f797a203dc5e74741944631e43158bc6817702ec05a874109521ff2593ca2b13ae1cb45934c039b823752600c96b023622da5f5c52d04292f862b9860d17a92f5e2708bfc85df037407080df05dd2ec64458b51154f2a9c4114b9183da234a594c84d108105ee6488a2517c205ec5944b8d97ae31425a2cb451cb524c672b89311cb1178662885e118a52c3614989f89617224c58646f3818e185c58542fb8de60bea11dc23b05f51bd637986f4885308ec37a42eb88520baa16bc42905ad1bfe5c686fe971f2e346d64b53971a36aa140c281172102360468b9085cf332c1734b1b98ba2e3a3d2c45316a51e864b187a50f410cee4a5833a95ef2ec45134abd911622cc44b82bb143e022c57b42b38566289a3a9c7db0ea529ce07f8b1a93f703ec55e48c594e6287a041c01f010517ee46285fa8fe71fcc51342f185e227ea4adc74912b50a3e5f5828e86ef0dd41bb833497ff0a245aa4bfd911628b2274ca2113ee13a451b4bd39922292c5ad8cc9198a0b9c5e940459442037c0224b318d9a2cc25fdc55715052fe619e8a4892432f445e7892101dd2fde14482c9056d22760c3889c9507289425d8a8297eb37546d98dbe97e701bc0674bf1897222d252eca5d051d2fbe1668b6286f70dec72b490f9b82243a54aca9516b5157e2138b2284e30a2413842b18abe0ac23dac7bd08e61ed25d5cbab16352fb60cb86a8893312642c44beb98f229725f4c4c7066d196651289d709761b842ac865897cf1b0433e4be58302069c56c44d589aa10425c9cd8317252e5e11986728e632a2c39842ef81c628a4177890d07b12a565bc8cae8c17288c18e860b03222e5a49bc9370d5d05ee24c8005152a05ea533ca290666299c196442b874a0fc416781ef08552f8e25a87628f031c3c3db878096f318ac64846238c460a3a490c0050a311c866528ca7038a2de2353ca2b12421c843534be1992232bc5948be115212aee1828e4e8c472f2c31145fb8bf62aea5f0c9890931115e22b8b9297bf35ac5ea4bdd81320a72078c0f101d92f6e66482e697b3316c5c74bd78872314a5eacd8117252f4e4ed82b10dd10dee1bd8e58979b12646424ac78db62b1a5e5c4990b65192622784498c9211225e4cd591ad52f1e2d986a2978b36045c98da6933326944cc4b85990a323c54b8c9917092f0e6dd8ab097833314158437d8932321464c437b86f60df41004bbf867a23bc101836115a22ef638786a0976f1b544f84bb58e2a26940b14b899cae2e2472c4bb3939e23b255dc557157513a60fd824486d313a41b449b593ee03624d8c9b5136228e25d8cad905652ebe0ff8ac3896e1d8a159c6db0be22b0c159427d84fa353a5d6c86717572a9c19f46d18d961b425d3c7090e512e962318592974722cc3294ba1909a29225cfc71311e103460688a2095db26a45764b9d866a034a2b2ca23136e15925cdcca5038e329a5ccc6dd0ce92e5e3e08202972b289c30a8a9c962f22c458b4b8b86660cbc4dd8b8a96f71c8c247481b8e2a206a51ec84d14790b2e16582b881e7288c4db854501e52db661f8b6c85870b6c16182b887ab11e41ea4b6d8ada2db23a9c70d0ea52de60e3820096471f745914b6d8bb612624ccc715103917a6514871316d917862f085e9040523560ca88d49247255420689988c1f32946574121824204cc2e54161863a0584101460b8c16183c5294517880a145a017c02f12452d7629a820295471ebc55187b294631cb445884bb13ae20ea372c6e5089124361f683f1146d1ba64868b7b0dd11b165bd86c48e6b2de45ae8a308e632dec39846d1921a1b4212ccb7916ba1cd412c455f96ba2de42af46ff921a1bfa228c90d08a108765ae821c895b2d745bc84ac8adb2d742b64a5d96ba2de452e42f596ba2de417a422796ba089a24ccb79093112065bc8b5d09011bb65bc86ec80172de40058c75191910a65bd842888932dec2244b93921a365a5c8cb7918e52e3e5bc8c70971b24346cc4a618bb21aba27ec72d0d4d0da627e83690821248e01f802c857b0adc53082bc888728ac2a78923088522fe33388be9717151c31c43078caa0ad2174cb79121a2d7417486d10dbe0c1a5c4ca13042224fa5c3c60515fd2e166588c7b0b652e0e29e88848c4318841584b81934e2bb259ec4cd16792dfe38a8b5096fb1f9457a46df8dbe358a5bdcb7b14563a8c4ec8ea496f73a8c20a8ea4921b36343f08d8e8af3327c2bc466d823e105448689aa873b0fd44dd839d15ce26520c9c1990325071e33681c714492de6633860918d12dde1d08784949728946488c9d14952d167258dd116892dd636d8a2096e72a2c7274b718e9e)))) (q (q (ReplayFast.packedGroup 6 0x2b6409d8773143e18642fb807d012a304c15c820705a20b3431b81ff0d820cf42c581070fab1f543bc461991660b7c30c46c18e2e17dc03e82a5012a1b02411c7d911411ffe61987a68f17025416682be8c6b181c591463197521cd2003c00705e628a4511854505f21c5c4db8949099513f631f8599025213f20e5ca23145226dc4a48b070a8a19c43ec888b11421afc53181290b262aa419e8463140a067c3a58604800f0eec0e5800715020e2a1a2ca2b1c8e10c44e04321904618d44124297867a12a440f41dd843228e2003c3bb0396122c50f800707760e3444587d914461c5c0ee853f0a720a5c03e82a518262ec4103884d06410a5e51181dd0a7214fc0e583bb000e0e2c18a847f068a28941dd838d11161f6438b89cf052e288416f808b18ce1e2c5018207147a0c845d8448b8af611fa1a2c7d90d7e26a422e860713e629ec34b84e114bd0c8625f81d0852f137c1a341dd8396214c1dd847f071a288c35f81290b26118c5a781cb07760e2c18a847f000e222c3ec8a230d7e07743ec84df068e2b0c51289a908ba181c14b41dd944201340ee429793e6297a0eeca2114461c5c16f808b1406141c2458213173a2892003c1cb16c2072c24183bb071a287c0e5885314461afc38b83bb000e287c51186bf00fa236c51081dd0c0e261462241dd943e01f446d8a210396000451183bb07160c540ee853912b609520eec07d0bee22cc46d8a2100f600040e5885314461afc1dd81290b261664231860504aa18fc2988195023e0cf41a781dd1002080c3ee8344800f0a5c510847f0716304c5a78395071e02442fb8bf7169a0adc45982dd05a218c429f8539064226a40c686070fba145c6228507104a28dc4f489ef08ca212c00381330b2918c651186bf0252166430387dd0c7e065428346038c062baa241c57b0df90e364a5838a8643288451285f90dae12ec4e7834718ca1f6c56c429790a6288c35f87170776236c5b182df17fe0a5c5a782d1071a0c84241853f0a0e11942ca81390ef1120e5a7829714461afc094859308ce2cfc1a0848b09062892283c33f067a2a9a245ca230bf2304431f80ff14e618c419f4483831604121a3c5f90dae1e9a1a2c9cb0ffd09561948bae83bb288c4d441cb94461afc38b83bb1452315c4db85450ce2132c5718577091609545318129067a072c0cf898a83971c5c51483bb18ae288c2a289b70ce2132c57185770d7e122c50f804b03962fbc510801700f60d0c1e080990a0e28920e5c381182604ec617419f8fb216640ec8129144626dc4008529155224fc0ee819f039611745128483114a0d1c1a289eb156d141e2fc86d70c8d122e2458a290e2e0eec62b8a230a8a26dc33884cb15c615dc35f850714521c5c1dd8c57144615144db867109962b8c515807b18261aac103859308c61d82283c3c114e228940268a21114e137c36b850694e3222c5118a29136e1f644508c570a8a19c42658ae3145615dc35f83c114e2289445985f913fe1aac0948aa9067a072c241448b943e28a438b83bb18ae288c2a289b70ce2132c5718a2b0916288c51489b70776315c38b8545099626142bb86bf188a262a245ca2111b62d3c24545078976141a3b2c1410ec931c64a5838698df1c5c1dd838b1826252c03d8a7098db1afc5114c6b8bde162a634c09d0679319e026871707760b7c609807b14e22a7c1dd842d12960e2a12fce670ac5045608a8924813b13042ca409b809a0eec15e82df04c6097c15a827b071a027404d807b0ec929c613d87470f7e1e0a466c4e309c229c2286c4bb13ae20e436b897717f60de40d2c465119a143445b81a515b1319641f861912ee026419e82b708ca233416887788a0f11f4026850695ab04bc56a4c638d9202ca630c33d08ca1de262fc241053531762a0867098b71afc302869684ab0e8412a4c598ade176c5ec42238dae088a5ceca21173a025e044809704f5294651080dd14a1315e4a6838a8a9728ac08a835d135514ce2a5853298ab15ec1c04c138776290c3b2838097e728840a0813b03fa19545f9430785be0c1a531ca2901f603fc2a08aa90ce11d9609d81fc8097012c3b2477b809a0b7c3df827a8abf25244d2888b13e6298c30e861b097e1dec60984630abd313e179838a97d71dcc2c541338bea130409981390b162faa626c6070d7e311224ec7930939312e4678a4c98932654573899095f7288406e8afa988b1a5c5568672988732bc1734bfb944a275c5fd4bc793b62f1a620cbe3177530f601d82cd016907ee4fb8a3703f6036a61dc9f316f90b8650f8ba905c130e66c286fe986f1a8c3158a22986b1c543bd478b8e8e1e2c3c146d19ac618343684c33955e19ca618c2cd057930be0488342858b0b1416d82ba858f0c6c1634c2b867a179c2c54c298c2a264a54dc5ff11bd1d06647874114491f8e3f18a9a8d83194c61042eb93d21b0433942ab85d60aaa613c83f15a220f23d7c3610f5d309651286d50bf221ca273ca2108f622c4611888909ce2b625bcc4b50a0d22b645888ac8c4326dc5d040bb93ee02ea158c62116f20ac2611c6db0b021f5c56c8b149743129c5d045058a0a05345244c2182c607444124c1f8132022c444449789be125a60ecdd1061d306e4a0891d0d092cf651086db11562cf2527c08b149d306652d8d6e8883059c2204065831a) (q (ReplayFast.packedGroup 6 0x287a131c94b0715012e50f897300960bfc1798a2b010a288a025c04b0776315413186bf1445098e36d8422809725cc02582ff05e628ac0428a228097026434386a509b61a5426b8973130e25f44c28ac913de27a41dd838b0702252c097813b169e012c32782b711660b444d182651452098c23281290b2a17d409c85f30b161df456285391445098e1dd838b070204bc4d1894b000e0a644d183bb070204ec097838b1296290c5868c13053608fc131429b853612ec4e98ac10e5e212c04e83c1124d0a6e512840d031a117418985a6853328ac11f826284cb18dc38a884b109202742a08aa911e1098e19e8b7b040509864db80848097012c1a142538d7e288a121ca250c222a0a0b2c593144628a44db851d0996073c3868aa909622004253868f0d3e181427d810102ca1442120c24b040108fe511853f0b32065431f420d8aae285a0d7ca29034325242a283ee8137181c4f983be810b28a44a48b0680ff181c4d48c4880fb143c556850880f728a44a4853b11960fba003c577000d018630a8af2805728ac08e8924800f287c04280070fba00ac4e58061042e288a030c9cb16d22b7451487a305f2237c511402b9456021404d80070fba0eec166804b00c228ac38b802b05f20bb45148a230a8a2524442406194420184026820b05be0984068806f00e601ec51182170c8208341c3407b80fe2bba039c9f316c500ae04287a30056288c626402b94522694042809b0fba1c5c1dd89f307022b5462b813b0056025403d807d0c8206ac2fb88b31346288c35f85450ce204a449f402b93e60eec042838b04ca28a462b8ad5134a0b343ee8717056e0ae403e88b3182600ac6318a63144615143388885025225ec4d183f7035e2aa2030ca2104160134515811d0776022c16f80d1173a09ec037807b0eca07f40b7830300e6018449281a10209025e44a8096813b211c19e8465013908f625f8732842f181c57a41a590821cbc320418f88c6063a06dc4b706c502a62038924810b021450f409793d2268433e40858136001c3ee809713e608f404282f915da288a042ca211116001c3ee871707760e34121821714520e2c18a838f072a02144e580a9009a222c1b1820705be31ba054cb370c36187421384bf0e5102161dd8381027628840268a2b0356047403d892518260214203841300de26d204bc09b000e1f741dd82530136001c3ee8717077602a4026820b11b62d8c16f808b012e01f4152823f04820a6c14c806f01b60cd4109826305f206941768a2b1446272c30388de84c7225c3ee8717071a0e040978a230d7e181c4d48507188a1e9423289e913de212c423809c84a72884026820b11b60b7c04b80d100fa0a9411f806f09b9085e38b888b071a090c4f987dd0abe2694515811d0702085c30d861d084e12fc3b087c312461caa121c74d04a508f64f987dd09be229c399874d0e96109c12182f9047a2cda121c3bb07020a14511423d9322272c23542178fba26944c889950ec21904103820d80f61d920d2c8970fba28a44d289490c6e2ed41b08c60815302a40d286071445069662286bf144502a60038b6901520be412182ed1456272c46f8a228153001c4f789e901362da45dc8e8f0e2e0eec1c68381071604bc09d80a9000e2ee41dd83810716026c5b48e8f11660b74106800707760e2c1c68b690fba1c5c4e9872f034a0c5451881aa841b08341918395062a0e3c71986191396288c46f88cf11a22b6436d87a6841b001c1dd820d04e61902106cb69145226941c0812f071a1f744c988c91196103c51140a98bee01f41528c13012a081c15c80a9041a04bc00389ef13d22da44e78217062a08f41a38a22841b098c1918315071e38cc1d389cb14461afc4d488df041a1e921d3ca2b00121862131c38b070204bc1c689ef13d22da43ee8a29042e269431b864512f6203c2a28a22848728a417c8717129226942658545144508361b1884b108e118c0c78c688013104c1068008847b1f741dd8a2b04c622c44e9421781521f74514823d134a18dc12189930752232446583a715b2085c5f546199cae353c65d822707760e040978c2d18b208ac0468c8900161bbc214813b1486399c6ee86271b6628ac72381ab023a01ec4d58095080e274407b8d9f0c622f4a207c6bf0a8a2e9412a4347939e1f7446f8be3068e136c1b142638e5e06ac4e7890711be288a0d5ca2b023a0d3a0d2c7dd13a61cbc4e789a309761b5c5148a47134a28ac4c9811d034e232c1a78ad9034a24fc62e840e8137026c0038a25139e185461d8a228137001c51289cf0c2a1f7451188df05f2026c0038a251446273c30a88df05f20eec3ee89a9070204ec1c5894b0dae249c5418619068e06045148ad9143e1e8c18a81ab0a1a1b0204dca2104c6026c3d18a2884c7001c51289cf0c2a1f7446f82f9143e0eec51082df009a025c1c0813b0716252c52187170116236c32989d100fa304c01a80d704c60cd43bc821308ca141a26ecc5f0531098e510808b07760b7c0268097144a1dec3978a3d06c2084c3c7833514d220ea04dc2df0776291c4d28a2b13260be426e809b0702098c03e813b0caa0ae2286ca250c2a273c541811f0fba22cc16f89d30a1a1cbc1a74619944a12ec0038615139e2a0c36b89270fba1c5c1dd89a5139226544c989e905f223240c08c570702) (ReplayFast.packedGroup 6 0x113443740978d86025a054c095056d027e2528564813b1afc2a2859881031f34094407d894e3022025c7d9135a212c5bf40099186302a003ca1f0012001c17c804b1592272c46f8a22806b0ab462c40099456001c17c82ed145225241f785451445001e02580070ff2399c4f98ddd15923a3c1dd82630716290c1c08cbb025e04ec616831b048e36cc6cf808d0c4e002c01a8add139628a471987a3071e0e546a7807d001200d403e872d1162256c06d8372801328845dd804d05be022c503872d044e194c5a68c5919121bbc214809d008a082c068804f17e601c41bd808117520dcc41e877b04f61cd43cd884d12321df459a880b08c6084c1b182010cc2027c34a80a91442022c16f804d077600241aa840709d102a67228bd30aa2198c3338a22813b30b4123808d00162eec1138c5919121bbc2148a21140e2b2456e8e330c4e367c6d98e6713e637747478a25191e32744c18bdb13b62ea439a8b5b1782355c2b08d7116a61bdc6df84510e3a37540968acf15161b1471c89dd1ba236ec6d3874117c101f60258ac9006a272c46f8a2280e72f442908bce806b012c1dd8381025e30b4123808d0016290c003813b0c4e0c6c6cf8db319760e2c1318c550ff2399c4f98ddd159227bc4f48e8f1456391c01a8a2117760b7c0458b63140e089c5a682cd059e31646a78c890dde10a4039897100fa0e3c21880f7009627cc4f489ef000e1fe41dd8c5504c60e040978a43027600d451082df01162d8c564807312e201f418d88e10946191446588c91096027434380a8813b027435f8a22813b108c04e8599033631aa07bce3301ee288404582df009a28ac1dd810681ef28946478c9d13062f6c4ed86e917822e145d48734815328042c9407d859a28a425187151096211c03e86bd14fe02a449a8c5c80fb212c514871501ed01ce5108b63059a022c5a682df07760e041c58c550ff201f41678a2101160b7c0268a2b07760e3c083807280fb28a403e83ef134a1c5435e85410151041e004820b09d22fcc1ac8081035501ce51289cf1536288a01ac3bb18aa00d43d18a2900e6232c4648ad90db6094c21140f794c60272039c0350f460b3403983bb070204bc1318c5502c903d62eb85968153194c3d2858b067a11943ea40358776315401a82530db6108a01aca2b0096290c00383bb070204ec18d812f19760e2c1318c550ff2399c4f98ddd159227bc4f48e8f0132135c34a84db0d0e2d345d4810712f61d845148e33071e0e5401a8a2b09ae136c3b08a2908620e541c78e33185a091c0468ba9055a31646448e4700160eec62a87f90002020456c818102f20a340948599001206ac1ac80f701521cd45dc84ff09f2268c18540a99a9e1bbc21486271b3e36cc5e984bb1446198c3338b16806b304c01a803d03b6002408e80a91772013416f84ff041607ec18980f481530e3c1ca80a9145610c46a78c2d048e023400582ad18b2322437784291c8e189c6cf8db311621cd41898bd283b70a345f281da820f28ac1dd8381025e1fe46ee807d020e2ee416f84ff09f2194c132872f0102076c4e9883918260474105806f082a00f40d842658c821dec4c9883b107e1e5c139410787761fe41c58a43070204ec0838e33145610c41ca838f1a9e32ec0978c2d048e023400582ad18b2322437784291c8e189c18d8d9f1b66399c74783150e5e092c0ed800904ca2f4c39a80ef01ee101c2a543158c82237c51140f5880e06c2054ca2b023a2f445e78aa101ee03d426880a8862712ec41f823f05310c2e1e6861284e7202448c4265939e2a6c51141db944a249c4e78299091d041e51589a5062e264c33684150b620a3203ec3bb070204bc51483ef134a1c542a089930532190413987a4800f287c02589f31592001c08382f900fa0bb451589cb11be288a083c10713e60eec62a88db1442094c36d842280fb0be42fb88b311b628843ee8a29134a2b744c98a2b06062b4c04a82b7059a0b44251883112921c54549833d08ca087c3bc812500f907464d4833e820f012c4f982ad0456023400583bb070204bc6168c5919121bbc65d810714521e8c6a7842907160e541c78e3304c6315431385f705ba22cc46d8bb9144236cc7338ddd159227bc4f48e8f0132135c26d868711d62ea46cf81db06c628ac723843103a212ec560823f0531076e5d4809903b6272c46f8a2283b723ac6cf82ad0456023400583bb070204bc6168c5919121bbc6a7842907160e541c7862711b62ee46d98e671bba3a3c5158e47086207444e78a9b144507465128bd3023a1cd407b8359080e0d42083c04b13e60eec1c0812f02760e2c1318c550bee236c51087dd1592001c4d28add145627e46098095040e23ac15b82cd05a22ed41858773020e0c5c286811d06a210544c988cb1192103c51141078946211c42589e913de28e4510830b059a1c5416881d104ca1d84083877903b6094c2ca42658e2a128c4d28ac913de27a44c9826515261a0434d430b934a27bc4f484db0d0e1d8413241d18e2a269461a81d108c61d8454942a594fe166a0b2ca211452288c35f854502c9012e02589f28533212c04e404b8096288416f829905e60c2c1868a290caa0c1c15c8b4f0682252459f82a5143d0a6614c8293052a304a152c467144228a45f782d10e2a10b214dc9d714790a660258a2111b6))) (q (ReplayFast.packedGroup 6 0x2ca05fc45f08da02fa26eca1512dd09de51184dd1451033e13c8277019d1f1e23c84888f8715fc3e547af896621344e787dd180e2b0229dca290402134429d47978f9a164a3c7c6d509191e1e1d982ff07111df61818380892320940a584908ef72d3c243435585120d523b9c47b12ba0e8a3a6c8ab05a91d2e5148399021d120e50f83350906080220ac41513b228aa3a0c0cd01f60cf43ee881e8e630bcc17f8a2b010a288a23ac1ff08ea1f9a2f9c8b304ee0fca140c28118a202341238c2d14ea314a02ac35d00a904ce2f9813285630ac4511472b8fb2303238ec7df17ad0e1e16f88b30e5a0fca17ac2f5070d057e057815e83fb1d940fe450d85ea1432378c0e70f5d1ba66118a208a4b1e1c29246e38e8e0ad22ccc8a30b31158650885608337186c0cd454191861502068c18901a11b466268a2683971f640e546cf987a287a111c22314411b163ef8bf08d83306c51442eb85d6289a35cc7db174d196e4cb8adf1321163e32d8a2485230a442c7451d8b02147212ec1ef04b909961198264812f253c04b46b5988a289a34fc7e918951a6e3ef8ac2849309246e3445d94560bfc22e463d899a277c343869f0c791a3e5148e330e611a064568a2a89d314e4274462992ba18a4515467d9622289a336c38114de0e2a333ca291182269c3e344859892264451582f9090919561158c590aae30b46238c3f07762b52318c765090d187662d8a268b77184c13545379396210a0aac5490a6e245202cca2b06a629b41a74055943e0d6c19a815503de2e42020c055008206ca028c05900a206ca2ccc8b31162134c15d453b846e299a124c84f1b91057651484a900d613445c540f18b762452076c53b04fe167c2cc40eb81da03c407584d082ab2cec37184d082a705540a980b282b305740ac80b2845308a412446198a8e1002308c9d7096620ea080c96b020222da2faca2713e6181c53d8c5a8b63181c2d3c9a71325165e1cb82f30f0915c651186071446151435f85708b1f019c0324565939a30a22b0c4a9141d027e04f8a22873725341cd455f92960e0a2abc5db17b115462bd83828a970eac1d789f68a831c2c394452b92ba2d620cdc57d03351486252849483f728ac0fd82008a3b186c19c45118e5a272c19e88428a1f289c30386c68a1b0e1c5e04507944613a635f84e8822b28ac10084d102291406544845889ff228c20144e58c0e139227dc3b315c113a64bc8a2287cb138c27083e489bb151444243e586c607fc1f286b4890701ac05b4481968628a2235c067016d113630381ff0ec214f448a44138d9a1b742c5440f8b162dba1e0c0c1023e245216ac7470e65064e40081930405071e51189b716321d82041c1c70105097616a825c877f1d1c59a43a99906292c64f8982874f28ac4ae8b26874b17dc50f4387855a08ac6238bd9190a120454a8a22854b158c15243738aee278a1aac2c9149d0d1e2c283808687289436b8926864b1b3c211414b828a052c5244323942a1d4a18bc0f914550ac625682b0862b324452e431385f20bcc4c941fd967e07f2185ca211776281c2b642d19a9e1b42152c6e70dca0b5a13dc4330aee09ec53f8b1c84f715dc21982a484e70b4450f426580e21404067426193962cda12ec3a50a5507762c781dc84a71d3c52c424d8132108a0edc465148903de4bb88f2810b0984514404f929230d2003c00701ee288c02782f90fba2bb2027c0f71446001c02787dd00fd013e0ed8a2b01ee288c04280070776287c0278a23000e076c30386b8809f28840268a3f05be1f7410b84150a96022c5108a2b009e091406f833503f71344125835283b7287c04c8a2b14461afc07b8085000e0eec0ed8a25023a1f7410b89550c82152c1a489250e5e09340fd8a23000e181c55686c683f72884026820b066a294406980d909a2036c459807100de000c1ff8765067a31c42bb825c83b703dc51189a9000e1f7403041ab934a06aa0e5c74717f906c64ad81fe83571d844c84179921a0cb207bc0f71446181a07bc0f7143d018e031832a82bf0d8c58740f7810a0eec23f81791442001c042848301160b7c51186bf05e6214c0af83bb169e0a1407b8a0310fa2204438838d10f608fc19f89a8833f14fc604419b91a214c20bcc15f09be021400383bb14460a1423f415f810a0eec23f80850906001c0af86bf1445057e0af8c451441057e5a788db143d00b6043802c810b001c5148a230d7e15144db8085141e2c640cf82f911921f3451489491452288c04286070d7e283c4db854502f2288402680070776066c4608a2b0ce6057c2d58598833f181c51489b70a8a25240cdc6f1132102162bb8a29144626dc0cd82ff010a28aa0cdc1ab0336067c5118606833f28a451189b70a8a1afc1dd88010362072c0cf83bb1439067e094823f04061c4c3388ae3033d072e0d88a230d7e28a44db81791442013400383bb0e2a0214515867302be072a0cfca23136e200455481d5033d057e119812f070e057c0b786d5023a28920d8ca1f02f228841dd88db169e0e020cdca290776315c0cd41ab94520eec62b419b9452288c4db85450e2a132a0bcca230d7e28a44db8545163205e42bf857d129228320bcca23000e31320b8c325036105963b084271321041e228870081ef0b345a78a4e81b704bc0b8816e809301240fe40d18332) (q (ReplayFast.packedGroup 6 0xb3415c429185e60a44179885b074a19b2148c72d107204fc4ae83990f52042c14881fe87472d2c2fb429180021c641c141d980d204ac1798009139627cc26f84e109c6228c52c825307ca28841b1800103b2181c51141d994be0e6438c887b0e2e1cb44dd88e30902246c024854f024904ae46889cb02561f7453c8a2282732e5c1064125824a23f2095c8d100d21cb44e5809912e627a44f789f30d4a1a543438987161204ac4c389f313de27a4468861b04120bcc3c28399129614cc14c848f0a6e20f451088b300e2035c32782b901560d045a78b3e825725742aa83a313fa173c239819703b20fdc26388b3107a0ae4139849080d301ec39689cb0522261c27a8839027e24bc29b84e513e61a1c34a86a513de27a44b98a291182002404c85e90b360b3415b8069164a257428087530e1a221c3428a3b123a183c095852502722ddc522460f88e61eac6098be88b3728a40d48715142a07fc44381031379140656c81ff1442044408589970f5113d6272829113e6261c4b98a29013222cc4588a2117fe0ae413982cd03521c543228a01085913964a48a28874b2d2c463431592ba1e241348202828b1f74101833d0e82051441e43078c1e1caa148ca290fba23044e584e51445083612288b30a01063661b831480d30f6c15b40098012081c50a806910220a542fb88b3031a288427a8650831b01a440882950bee22cc3ee89cb0e5a0c7c4978a230a3a11cc5ae406990220a5400485f71166004c103811106c61f7400a80691022026414a85f71166083430d8bfb031a1944038868b095213a2034ca21060e1cb43a28ad7142a0e1c29b84271246254c4258847144629fc034420d8012081c50a40098012136c510810b10220a5400a80130bee0c1c4598488832b288c35f853f0c7e06542cd40098fba081c0048811052a083445983a4841b284434a86a512e6081c1b18811052a0a443ee86b903fe19440a58a23041a0bcc04c82b711b6001c51084f51432249a106c51d0a6a1eb2004ca29001207fc20b8a2280d314e4106806900ca289250cc8510745284610383630fba272c53c8a229023081c27183630fba27cc4e58a7914450a4650888a30e5a284410384e306c61fbc26f8a210522289452a88110a6d284604c800d0026274227bc4f709ea1ea248dca2910f6246c34e835f066508864ae8220941f010c06c403f9442080419a803f01a513a62748a22903726dc40d4a0d87662b52502c7dd139e11523a6c4df13e61d32501c099084527ee30985770d7e278c101846507a216542a3894b0655191e3398aaf0c8d23fe1cc812f0711230e1da83b10f6522463518a5d165a2242333ca29134e23043338203159a27ea235ca1f012a11aa0d4c8c30ea606a45264109944626dc08485470e2a252447f4125824a1ea24fcc747182d277e3de8c0093b3052c61345858b0a0e22365c6050fc50a3617f83ea83ef2f545c986df0d9507d651286e10aa60a320f9c1f703ea07cc0f885d514fe1aca4e6c273143127064e585b08f93252447447ad86c20d9c4ae84730f911e1e09787868d8328a44d286c08ed31d643b487ac8137026c5738c3a936b28ac08b835d018126b63c48ab515711e5e05880ad1292118c3cb49a18aa60f1a33bc0ff0ced144e3ee8216864f11ec3708512862f04bc17c8327073228a4460831682e310544e78170932f0b345b14983987e176c4ac497987522f6a4bbc273056d09e623e827907e51076038841c92e30eac1d78a368b672db42d943d385f210541e9845492df2e0c51449698e5a2a121adc8c109c9092e515824b06b6016237cc2c901511bde37b86f90dbe35ba285c50b1441090e2a982428ad30ab42b44513897622c428941ad882a06b20bdc17b178125666238bd892ab288456c8b7903fd055605780bd018e186c0aa494d876a203a059c825112e02ca493c2730db61afc0038373067e1f9c23785d7067524961da83b30aee172a491c72d12b21eaa47fc8ff1451100e458840304a9248651386db091923ce3ec88248e47228c39288388bd7327465942579ac618345ef41bd98a2314c2f285eb147106ee5158723037a06ec12b41ad823e06b45414125824a1eca470c203117e12cc33148ab944a1b5c25d8976914f288c3038528914b15142ce486b90d62882448cb6b1241221623d8b3c90f70ed41c44853944a185454146038c06288a1dec3bd18d521461da866c90832524338440b8d7e102a3f1ca230d7e027a33dcb2b152d061e51086db09be1f8a0c1c183030d10e66298c51194a329c5cd867b0871203e2bd8380830f061c294480b8a8a1e5a3e1c6a317361f0a3f8ca2b07560d5c02c4223944222c4111465f82c6209443282028c03197c0a486008ecf0a243b341c5838a18fa3f4c397189d1f0e3158a91144a000c5b58200897f02b425f87c28fcf03a4066861308ca1652354c72310a2210a295c46f0bae0cda25bc8b10e5a24bc41c8361096e285429545099456275c39686a886ef288423d88b10dc212ec28440a386ee27da050c1ff0e4a1fc203bc0770142028c51b47e58ec22e0229dc89106c109861b1826083571f740d544838ec2269c32d43e386c210ba1e4c2c90905043e087853a861b0c341a0408f811e0f221bac37503920f8a3eac7e503551f2e38a874088db1ef44b4445f916210ba059c81f0952) (ReplayFast.packedGroup 6 0x173a048c09113a11b163fe85eb0d731b7c6b5469194420b7c022461f8c3e0e2a347c5db179916062c08b38855b0ab45ec8b1b14ee15a2346c8b30571111625d84448d1731e43458a22829b288436d847b02991a2e5a385750c5632445e546858bf228d2340c8a3024919fe0048b488cf7080c3c98b9e8cef2f640bb82268cab28ac1d880588c9b12c4594464b929224b22e3c9b7103d013602685c68c7b212c2ee8c2a86572524195460f8c96184a2d8c5db17b107e62ab8a4a836f07e40df806d036d1116458883a86b715a45e5432b88c60caa196c8a313f1036e1d980da86470cc4540832c83e3289c0048615053907ae20a840d0b6107a619181fe83cf27bc0f581e903ce07c4222835a892f288426f8496844f089c5ec8b1b14ee30122fec24513050c1e2ed8bcc84d31bb4134423b860e32ec11585550aae1bbc11d8bdb18f20ea213fc5550aae1bbc0f9827e8be715542ab86ef149609fa10ec245043917ae6c38b528bd3361c5c745cf9b0e1bfa2cecd85171d166e52d86f68b2f296c6b8459393b61bda2c4c9db1ae10b9e65882e68aeb32c45e0456f993a32d2140c281190d156e1408c8880170a04005408d811a321a2abc08d19111556046800a8a831cd42c445338e6a3212156c2ad0add08ae156822a844f089c2b7452392960ed41c5448192921202125c0fb049511ae43689cc829b053431e414382861ffa067c2f9019d005600a846a81432dc405044dd818e137223acb87144d0bd656c847485630bd415845018e8e1c72034c8d100d113a630d84e889ef15d44d044f58fda1c8a272c9b3128d09d613a8a2a897f02bc25f44cd819a1bc213cc3b504f10556465815489830ed42f940d181a2289225bc5fd0d8912b60738676860f12b41568306895b2eec113822b0aae2ea40c6430784560c1c4c1449d899a19ea24bc885144112463bb87750b2502963a3888b014a125a0ecccbb055a08ac046818d0aae07642fc8a34890315143c98715136e23c21f2c5770c2622921f0c74714590e8e4d4833e8497184c29f859c83b30764125432b8d7e202a148cc7905210c1e62c8655185a22b45068a2a85230ab4115808d001632ec64386ef04762f6c1d4855718b2260c6168ba9031a1954506868084d31bbc134424b8476092c5ed427f97b608ea134c9790475092e6448a4a848b089c11541f3944a323c31585ea82bf17e405e857d0a72057a0ecc00b19121bba0c6ca211776281c10e418994560bb412541698e5a14da0a3c5810db61dca095c97107150446256818c821b2f442918bce821738cc381812d150e1a3a067c2ed019e0f82004c009143d033e0c482fc80d3155413a404f8aaa09fa004c95d025601a4179872d0012272c3ee804f072e252c06781111442051c3b286fd021607cc459887717fe1a7c0b48069009e272c004872d05e604ac04c87dd019e044451081470eca1bf408581f310ee22cc04b869f115e252c0ec811f0aee04340fe82b90156035c0388c2718da0a620b4c269072e288404c87dd0dfa07cc4598097113e22bc4a582f3109a0cf4425836113be11942608a150dc61e641c0849301ca09140238169021a0d02134c83d027e28541f28268848b034c590824483e720e40f98124821b29641cb894b05e602645ff83e504d22854371813d07be0434348426993ce040419e81ff027e20f20f9c13f1429051e4e580090e5a01a4179812b0fba033c0888a2100022c9452c85f711660a441c3411189ae22c456c8a151072000460984f68217076408586bf1445042e1b98a22819f07642bb80cf04d219fc1b98a22819f15dc034804f072e252c04c872d02561f740ec89cb096e288408588b310ee22bc5ff869f012e033c50a87990ca604f409f8a73184e213414c867f0c99033e04b89e7067a20f409f81ff020622dc1b089d90292051c4ce80cf0821042e41c892f027e28543da888c819f1b340f9404f80d20bcc3c2857702560e8c34f8a5915b2288403480990fba044406788b317fe227c4578097009e0bcc4e583830ca617dc18383cf0aee0814081810b06821e042ad805b06561c5c48c87bd1066288a183c1ff027a04fc613884d060e120430984330e1e21244ce882689031eec4a286af12522cd21f2c7bd06c20cf44ec89a91445033e179872d139620e409f81ff0f9a042c3d48007019e0e2a1d1c09904a6044409587dd00d20bcc3c2838b0fa6033a183c84908260c52129c8b310ee0e92067c72d1396026429b8839125e2124038813f062a08cc556868d0d2a033c3d4810b03fe0d8c52f88090e51044609587dd03b201a417981111396285404b87850fa604fc21e8c27115e1e6442688490c9a156c33f8413128a0a62027c7dd00d20bcc1c5804f04a62304095872d139602641838753074a22cc41c813f0a01094e095806905e61cb44e5809904a60e942cb87d3116614dc4978849062a1a3434a8b22809f04ac3968099119a013c0888a15161204f409f8999174610f2027c12b0e5a23344e5854115b2288402782c905122ffc2cc85f3052320e4085813f03fd013e2a0894911821c544d2834b009e0e8c4a48715069615044028a0113b20a421d1ca490f96127419e4291893a23a20ecc06905e60e643ee81d9052222cc1d1838285231cb44e587dd107204fc0ec812b00d2002450a8290809f013c5008998874b))))) (q (q (q (ReplayFast.packedGroup 6 0x289c4f9867313c209ac2c6853082bb162c47940f1944e27cc2bd85b9144228a405080011456083c20682f3040a084c08b89b506a21cbc1da837f075624341988a230a8e187403c84e1110204943d4897f01e103b65108a9903120b7c01f40a1944e15ec0e189f3038a1a5c0508a59197604dc0a08c2d048e260c2ab8b9514962f6c2f98c3f07ce2eec2ed8ba91442287c503850d0b3628940658d590b2e1ae43398c91004e008c10281b901da38cc11986cd0dba27cc10284e11cce18347238a2b143e36cc4388877110221f45d48a211d1e176c008800f0faa189c03d82670e0210c417681a70b3a36fc6ea82f70e6e0a9472f8e4f15160c3c6e88dbb1b4e36a46cf82c9052e0574168891914a2062440b817f040103b64a480ec82ff05fc54c415d943e0b2451582ed14420e5c11c826d02ba02e406e826f055208e41cb8a2b05da287c26883d902ba01641fd83f90a9602e2154c72f085d0a5e58184a909d109be51582ed0d2209bc2688654834f2eec5108a070a1a35645ea8d6b1ac629440c482df007e2dac63c82588143289c4f981c3172a15ec1f381c5143e28943398027004a028417c88cf1192069c514874f0ff61b3436e8a210552062416f823314a22884132803f052e13d2154c9f31146099c21740a1818e289c4f981c30af6071434b84e1040a1c240504297882a2a62133c7bb0f72025c2088409133a26520edc94914fa184c0ed8202838b289c3038a22831328ac1d881888387289c35f8a228373289c4f9826109c21a5a043ca2709be0aca01fca21010e00fa0dac6bf144506360f98c7b075105161dd866c8257355c2c4404d88fa0132065ca1f1442281c5d48bbb1976176c6168a23051e030e3f98c90814b210451440958d7e256c30181fe80f3289c4f9850e80af0e6406140018002288c04a80570e8a1c943fa80c50e1213744d4897f00f20cf43de842f0f7a2af448c40799086123c50f88b311462af4510805d96aa2092000cc791446025465d80570e8a1bdc39287f503460004062870909ba25fc4d482951c6628ac02e8631187d017614486271b6618346cf8d631a9e2ea4115808d00ba287c0c685b107522f6c5ab87fd1b7e37545108a071c8e28ac21886271b660a246cf860d1ac6353c5d4822b0aaa01745dd8c470b62155c37784290df6114438082f70e6e399c17f8079185a176c2868d571ad62f546d38dbb1ba20c3c5458e4f1cbe158c23482d70892113c1a28e3913ba377444586810a46308204ac7090fea015c3a287250d62289c0d18a2b05fe00044b08095144e28ac511807900bd02565118c79184a24ac02f83990f0e30fc065860d1ac632ec6a786ed05021bbc21486fb1cce261451387450dee38cc6d981a3145610c472380b1018e0fd46cf8a1f1752189c228822b0e02311c5ec8c8307522f6c5ab87fd1b7e375417b8737012a324464c8b471aae35ac5ea8da71b7637441878a8b1c9e397c2b1846905ae112422783451c7227741728ddd0da60294168830b0c45032e4f28173018704dc51740958d0a289a03cc39900ef2d2c51740758aee2eda02fc6bf06e5017622f87bd162d016e45889d280af289c02b86d500ae287c5b08a270aee18543ee839713e225944d6805b059a1f744be89f311da307c346405b97ba1a641298bb280af015c0d18a2b05fe2b6c3f483b5144a0e5c0008a1f059a1d1402d83df02e6062c011878b04da22cc3df87250f65016e50f81a314560bfc56d857b0fd20ed45b08a25081a1d9c02d89bb079e0fb41f88a2300ba1c243ee8745059a068c51583af076a0bfc05880c5018e022c2a58c31057e228c050874309fe1c9416d827912fe0aa423d812b00ea083202eca21144e1afc03b405b834628ac17f8a25081a1f7450f8745059a015c56d87e9076a000406283eb16961c9437b8a2709ba032c4bf805b012a1bfc07d80ff13f6288a02bca23034628ac17f8adb00be2d8451383df079e1f742bd87e9076a289420686bf0c0e01dc51080570e4a1f74062805d12fe137202ec1a314560bfc56d8025004e2d843f483b50af608e402f8a270d7e01dc510872507be1f7411a871707560ebc512840d00ba08cc1068145022e13140da80710186070c03c84f50595051619a8a1e80bb289c30386bf13521e2436389f3028a174c0c1826a80af0d0402d805d036a015c4d4853f095a14a202bc1c5036a08e44d482350e2e287c166808b04ce015c0dc41c586ba07142a283228373287c19a82010172000c14b4145828a0cf418f8825027309cc15c4077944e1f7436d8b2b0dfa1e2458b405f846a1c5c0d18a2b05fe2b6c2bd87e907560ebc1da8b61144a1034511870b0e9e287c09c8a2304721c5c50f82cd0fba15ec02f805d07d6145c51386bf07e2181c24b89f30372195c04589f710e20afc5a082db00ee0aa209cc70d00021e2c45980950e9e1f7405880c5018e1c9405084ff12fe262c4c2847d08f604941098335144e1afc09c470d944211ec27f470b9446287c1668c31056e289c51080990c0e1afc49046ff8d021a3409245739ab215ca37ec97d13021ad2054c2cd0151068e05880c70dfe068c39388cf0df91bfe20d8727119e1d1435846fd818a13721c8ca270c0e2bfa095c3910255074e4ae81d28def1c2c3ae450b9266080a24eca2108f6127428546f187620e2a35ccc390d72) (q (ReplayFast.packedGroup 6 0x8fc27e81e1127e0cc213dc8a30d1907860948801047e080a06dc7dd0c0e26dc06d89f30909075e3a483dd06c20f9a0cfc84d094e188440d87e112ed062e4e7851280fb01f451285f90d7e2a72068c747057901f60038a25074e062c03e8a250bf22b741b9872d05fe034436a8a2481a303440cf88b30ef617da0cfcb3306ce0fcc50a894d0bf5034651289d7058e14ea03ec007144a17e403e8a210d36034426d876103ea07a2068c0bb044501f651583b3031628942fc808b07da01f44e789a711be0be446580d1142a19b41318381101e12dc0a0813b0d0e15144e88129065d034605d88cb11920be43ee871513d227bc4d38a25139e022c1d985f9033e04bc1dd838903ae0be41d98a25139e269c4f789e90fba2324465819f025e0e2438a85f90daa03443d782c905f20ecc097838911921f7438a89cf01160d8445b878308ce201c61384b90fae1d842308103111a166460782a283af075c2a186710daa21ba0ebc7dd0c42232c464871513d227bc4d38a250bf20d8461088b712d6224c23381d7144a118436a81ff0b820f2a0ebc203067a1c7c35080b303ae235c36486650c7d03462a180d10ce1067e35f854512921e5c0ff84b9096e12940cf40f390fe1fe4145828708aa1d9417c838080fb01f451582ff01f101f60458a2b01e622cc03e877b0dc501f651286bf0a8a03cc4db83ed12921c541a5807d113e22bc5688c25067a247c101836103c21a84499893904f503ce1f686bf0a8a252451280f307f618842bb8b2f0252309410143fb944a252405d89b70d7e15143cb83290afa0274094807d184a080c1b0871f0b5e1eaa03ec0fd00f903ce4a48715136e1afc0458a250bf20a24164887f069603ca1f6c08b14560ecc0c58a250bf230c41d288b30ef6273c4d38ad50ff2264c17c8c5718aa027459787af0c25062e51287f28107296430e40518c0e120a020ca25008201440414109897220e2049c18b0211023e049808e8713252c1c443e788c21dfa082c209020a151c1dfc9a90d3e2c640ff4357872e252c1df40838106229a040c09f01020d5a1e4c00b0dde31e414043c19a9e358c3068bc6877f222c1df43ab97520c2a010c3691231007e4f583aa8033008400f8019143e022c1e441998332190a1a4c0e90a3109be6b18c1907d905d66ac8d6b08ad05be65384ad1949055e4a48157145502ee05d812f0d7e15144a4826e82b70cf419141578c960fbc1af82ed0055036e4d3860713e60a144c884351196296205dc0bb0fea1fdc1f340bb81761afc2a285770b5a2c7a05dc47b06e6112450f8a21011611f41e0820b003a1dbc515811d0766036c0b785bf0b6e11e40ba86b701760be451581eb03d20fec1a440bb943e28ac107808b06920e24203839f02b6055c05d4449918227021fdc20715e10fc651589950f2210541a443ed8c1a1ff21f5c76114090f9e2df84790899067e352819f0532309a1e0ca25139e181c2e285bf08f211cc43985810796238420d8a150ec21c1c22643bb87660bb447f43af8d5e24d42854357936e1afc2a287e310020d5a1b9c3af025e06e42438372875f1afc2a2894904dd0eae44784e486ff2ea42b48a1f179622420b7c3b3025e05ba1b9c08514550d5e3e2848086630d8435040f38c7603cc4ff88150a5d0cbe252832310923022191c4a50fbe29220e7c689039e064a0cfc0e701fe067a18fc9cb11bd0c3e460841b13810bbe24c868a85cf07dc6d342cb988e19da163ca2513ae078a154c9450b290a960c28bec852f26a430387dd13962b7422a8a2905f21e8a01fcc91007d042608481048307060c400820284df16b453241c5979a071200bc017058d099e5ea85e883a31f740e8425189522e2a11bc2130a6632620e2cc911932071417340539832014a109c5db0d15070e64881c28247355c109411b8246046c2ca403f979a00fa11acbcd0931084e2cb86c4838731e445c81c2838b31e45e541c38bb61a2a0dcc2f313e905fe2248e67089d05e607380fb01fe199a00eca2100da037422c401b803a006c51083350116283a0aec7450ded03c64578674818330fc2fe856d0d1d02862eb86248047030401180a1144e288c35f80ed8cfe289a060ca2713e5022632f843280f3292c1d487f318f5014e3fe8a1b0bd500fe64c868a804f151c58f402592ca0cb2011c1b9144e008c3038a228047287c51389f3004e0094011857b0b72288401f80dd00da034c22c82af04662c4c029403f944e27cc2bd85b9144228ac050840d0fde287c51482f3026e08140768001114600fc15782db1446187403c86bf14b214e40448a230a72001458f859f034e184a044c0890952180c4ba8a170b3e2c7a044ca2901420bcc50f8a2b081a289c4f9857b0b7203b45108027004600440078b030172134410080e101e100fe51480a105e628ac2068a2713e605042bd85b901da228c5108001041e1fbc0138025040a034c06f80e301c21344078803f000a05e451389f3028215ec2dc8a2101c2038c45180a1145628a41798205076a0dfc1d582ef121a1c5c11b823501120cc40608547012e222c3a38501023e0f0448c843712fe25d43dd8b9902b905e602c83510e5e022408f81c312fe05fc13281790a8e24541288a2282f328a41798179071e0d5c19741c3907224bc13285ba837328943f98a22834f0f1c4ba880082ff) (ReplayFast.packedGroup 6 0x367c3ee89a906261e8c6a782e1060e177c6ab82571b4e36cc6ee8627000e32ec5dd8245044e155c0f98bdb006228a451285f90fba006c4eb89a906261e8c1e08c03159e38cc13f80f908a21c0c0968e671b762ac471c82c7138a158c094820d021504ce10682d68253006c35f8a250bf200240db410b85ae11a439d830d08623912036c13b0282288404589d0804338e4163401b806200845148a2b0d7e0ecc303806d006228a4515801b076611fa036c47f0af61ad200dc0311452006c010806d13de28ac17687a313521f745d083bb076615ec085838d071615ec3ee869b0d7e04a42bd809713521f7430388b10d7e03fc29f8b1f00ba2aa42f685ef0b1620fc10c81dd082214b410a84ef09d61e9a094c361162e254409485391429042e4f789a90fba2e8404b895b11621afc51583b305da10544bd89bf0c8200ac397835f018a095429c83c7163e06140998361067e0cf41018acb0d4101b65148a2b076611fc5148a2b05da1e8c51286d70bf20eec35f857b0d6a0bac4f7810a804300c45148a2b076611fc0108031145228ac1dd801b000e0bb43d1860d1a9e36cc61682471776089c2ab82371442281c6b186271b3e1afc2188e471cce3774719857b00da32ec1cd84290df6181c3ee89a908a21c0408a812d17b61cdc1e08911159e2dcc72f856308d20aac106877b057a065444b87e7067d03e66b1860d0df500860188a2914560ecc23f8031145228ac1dd801b000e0bb43d1860d1a9e00846d98c2d048e2eec1138557046e2884503808b1ac6189c6cf86bf0862391c7338ddd1c6615ec65d84290df61144380812d0e6e01b41cd860701f21f744f489ef14560bb41dd83b3078a25f43bd872f0c9e06544598299108503e611682d7041a158c72f8b73159e24441e080f917b5045612382270aae03e62bc8ba9023501b60188a2914560bb43c24021997636cc0188a2914560bb472384311bba38cc00d86271b3e0eec0038d63185a091c5dd82270aae07cc11b87a31a9e1bd430686fb08a22f6c1e08703025a1cdc7338911159e2dcc72f856308d20b5c32483451c722ac46dd8da704ae355c2ef8c791905006e515801b006228a417682f11486004c609401b8042006c30386bf0aee1ad200dc0f914562884107820b011600c451489a90fba047401086070d7e0ecc1768b090036085c0c581e1082a0d4408a835900da2bec0d982db037e187a07cc021144a181c51a40f38e4a274a00dc7dd00060bb41dd83b31442006c04580df008601c406985771166065419e81a5184d025672f82d70ac60832010ca2b01f200c451483bb05da1e8c4f789e90216047430382c9076600844ad88b10d3626a43ee89e913de1afc515841512f626fc32083510e5e0d7c062864d03fe1f3404a83c70a7206544098819163e0d8435081330305008651582ed0f460eec34d89ef13d2042c4d487dd0c0e1afc1d980f30042026449040f394560ecc17683c500021cbc04a8813091d008634d86bf01e608fc29f8191004214a211fc8b113462c5c1b084710f621c9411f80948043205440c8020847f205440c8918832b08fc54f819485cb37441724305860a1ce2186ca8b0e710b1e5458e50854737046eb424b9b7e1c1211bc5550ddd002e00586ee845b3a3c39f421d9d1e1b9a106ce8f0dc907ae1df8a2283c331241f84095812a288a0ecc6bf07c90246423863c8027004c04841c781fe092a040c081144d06de3c78a26815b02b419541a983b2289a00ac0130029031606284dc82e70a1c11641718c8e289a0b6c1b71449055e3428a2680d301a4515414589c612fa029c05304dd046e156853282171a6c45887dd0c0e1afc5128343139e1b5c25d831910a612bc32e866b108a11c423281330926096c4a288b702da285207cc0311bba2884503808b161232ec6b18a2914560bb43d1860d077630b412385551776089c2ab86ef1a9e31e41d486f50df63a3c6d986271cce2f6c5ab8c390216167412b8d5701f2089c63c8c830c562d1c5d4854081f332445dd8c2d044e2ea4170823681b7288406f80430419035e1b08bbf023625aa06aca2101b2035c23e8386817708c40b940a7843a2f6203ec58b016501962288702806300c403282f305da28ac3038adc80cb00c4032860715ba0be40ab807c812711b447740818d760c92032c03105fe02145154031806228840328093028a0202049c06501f228aa040c72d12ba02ec037c8b107e501960188a2100fa1afc2a28797136e1a6c00388b100ca1f14396864b03d2285c05d88fb07e5019634d86bf0a8a1e5c3b0815680bb2c7c0948aaa806301f4045820b136e020409780310e2a019430387dd15ba28ac1d9811d141a0eec06d831701f21df41c288df15e227444b7888702e2081c310803d0176017446d81d703d10176459846b10520172032c07d0116082c040809300620c3417f80bb099e01bc0328a2b014e001c244409380fa03540408373006204bc045872d0126257c1a083870bee1b8c45181450f51035604080f91455029e45988b10b32029c06a40818102151435f879700fa181c56e81c702af28ac3ee8545136e07ac0ab408192921c542a289b701020be417984ca810307840d4808083c301f42bb81e08103151435f87970c0a252404041e192921afc2a2812914560ecc1e2872f136e117438a86071002))) (q (ReplayFast.packedGroup 6 0xad20c2c1851c65002e140800a8657156c00543258062156a18cc2bf0ab508d611a868a861f189c4884307944222c424e42f18c1a0a6a160cd6317920b02177c5e704050b9e2b982e6850b189c14242cb837a21a42f041139ac6044a163c33d0bc60242162c1c50872310a160c60d04cd096645f82030a9a198a125cdb30495004e15881111ab20962006c00d002500c6115803101ad0afe2fe82450595097e730825e843b397c10e42b59cbe097a156ce3b1c950aae6ac8596845b399c11642a99cce15aa125c5cf04950a96228824a853730e438042978b9e1c02149cc390e050a162e787028237046c2bc427f979a15e20fbc1f70bd109ee0fb8da884f32f546d4425b93e60ad20d2c25b034904ee2da813a82bf0ec40af40178022005a056c0b10159096e00e830681f30bec07c425784d203e211fc3b50cd9086623987aa836305740d8420b87421c64517418f8bfe169a060c0c10ada063a08ac1150f8508162ea85d90c1d007600e80d683fb14d428e40d593e603520facc3f05d107260e4898e83e70ec4176866c83d7269450241e3882e0c3a0f0c9cb118226943ee845483932b944ca41bf934a18ba0cac58b032906ce3ee83a2834b176c17741a392ba396422d88f50999066e51284b30cd2163a0cac9b11041063e64c817a831713245144185820a38c20bbcb4b141505d651286151005057e1da8442828722cc16f812481e722c43fa80f2825f0b6c097411d823a28920a0c9f305be114a09dc5230b521652097c2c1057d04a621982a91471047630b81f4809b08cc0264115987e045203bc3a100ed03163ed80c4823326941f54115985a176c1ad40c58e4a0312089c1751b4d042e4ae855908310426186873b0992391a082c431156504062d0896a81b715444d640cf94561cb44e582f9019e0bf437583f681b311cc375848881af08ac4c140d58ff610d2055c55b1495024e458809280db273c08440439aae2b3c6b58bc51805010612d8202806301b4156402b909210ea00dc02b00361d32015c01b0fb200ac018801b0056010400d89f28083072c004403193e601fa015c031145228ac17683b31442006c3ec8607015604740158031145228ac1dd80070d7e181c00d88a30e8e27cc00087330a0229643e68539163e121c2d58142805730ec06a89f31352105432089c703c200ac397835d066a26a408e8a21041600c451483bb000e1afc04582ed0036228c3a3809701ae11f402187b109a21ef410880410a7e0f7206bc6bf07661f642bb80d9083a0e3405140d593e6062a05fc0a3128a162a055c01b144a1fca053c9bf0a250256510808b0d2101c65ed83c080db05dc4ac401d844e05dc053401b803a006c00388ac808f22c44d7843c803b001c5dd824500da28841058a070116006c7338ddd006238cc5148d630e5a011c30389cb0c4e237c14b87dd05f2353c06d8785062e18344a58c2d044e155c11b80ab1b3e045437a86fb08a2007457d837b1b661c04096807107822f6c65d40718fba26a45d086071396237c18b86bf0a2627a44f788d1119e189c3968db312222b3c186822d05ae08342b18e5f16e639141d9890111f2122c05185370646227c50a81ff01ae0254080401d8156367c6b1801b008e0a5c3068d4f1776091430389cb11be144c18b8c2d044e155c11b803114520be45108a070f0a252c3ee81150dea1bec22886bf00da082c396808b01b627a44f786271cce377471988b31b6614dc38080a3025a203c1d982791976391400e8bdb06f601c2055c0470c0e006c4e588df0a260c5c35f82f90f0a0a5c4a589e913de1f743968a2101161bac29b8813100e2034051842d0b0e141a051c2990a7e0ef458f40958a7e1afc4d486070f760da432184a50f9a2c7c2f681970b160772038c3c10e6e24441168acf16e60252023ca21011601b400d803114520bcc5b0810b0d7e02ac0d1800916121e144a58071116609ec15a8653008e0f7c0828749017d01c6510808b13521f740188a2905e61e141ca838f0036272c303806d0e5a082c41d853700e2213c05183d707be0f3c5a7877b098a149c4ae847f0226046434e80d507720cd41a0898513ee0dd4102852114bd028e510808b16120adc44b85f705c60b1400d872d139620ec03887dd0a6e26a40188a2905e61e141ca8b6112960e3c004860700da042c35f80bf0e92028c04b86070d7e15ec142819513de0a62051c95f01aa03844fb80a3121a101454781c9114e259c24a40bf8fba26a45d086070d7e2cd405f853f113a066c0f540bf8d7e15fc05f8195067d042e09781b8815700c45148b6105e62884045801b0d7e068c004815f16121e144a58399096e285408581fe808f0a4c14a8a2101160d040fe80470156034a036c01b0cb2289400d803114522884045806d03160bcc5b08b090f0a252c1cc86bf1336068c004815f096e28541b1810b8f9a063c4a5872d13ce042c459827b16be194c2c8829b10cd042e396861113ae0de429787e1112e0ada036c01b144a275c2fc8031145201b4396847f076a0ecc3ee89a913de27a418987a30f0a157c1cc813b0d3e04a435f815f05321f743d7810b184e12e450a413b8d7e28942fc853f03c60a943498b1e82531a9425b87cc82170d8414c88b7184e118c481406d9776006c51289d70bf200c4514812f197630b4113800700da) (q (ReplayFast.packedGroup 6 0x36cc31380ed00ee022c5128b091b3e32ec513801b187e035c0558bdb07822444567860d1ac60f246a784290df6041c18883051922391c55d82b505520b5c0bf8e5b055a0c2436982d1003e022c5848ba913521f745d08a270c0e31e42158399041e0bcc503801b197615dc35f85670326027c2548159016e03940c880e301be130c0e087210a96023c3f841918d4616cc5dd86fd036205540d940219c6604b41868021056a00cc72d899f1c8e00244d486070d7e111c1b581ff064622d42528191077107c651385770fba248437e84ed036507661b58368836711ec1b083a7162d03b6042808b1b66189c00f8b091b3e18346b18c2d048e32ec513801b130617cc37d8107187e02ac5ed86bf0aee017c2188ddd00021f744d4809717420d840808e33025a04246a783c112222b3c0d0830d13722f146dd8ab100420ad415482d702fe396c4cf8e47088e03b400489ef07220dac36681ff017e0c8a0d0cc2d048e260c2ed8c3f197615a401f41099742289c2bb805f0fd20f141da8c170eb21d6c07a833e82031afc2bb805f081602b42a28465163e056c0e881010899021613e8a2903e207646cf8e310c4e007c6d987dd0c42021414a8c30810b02145d48a270c0e006c06b8a29187e32ec2ed85770d7e068401f89850d6a0c2a042c109010a391a084cd4f003e37743068d63045632ec513801b01ae17cc37d8107025a30fc0558bdb04de24445678b73021226e45e28dbb1562267c12f82a905ae05fc0d98e5a84fb0214515407780ee30c20d9ce591cae24f40d941f1945226dc38a8a2700be102c05685451292119426581f1003e022c58441f182b61d820ecc01f01162c2205dca270daa15dc0f8401f803e1fcc512401f944e007c51086db0175072e58f843310ca0812061c16f19761a8c06185b2836725240ec8465146500060ae80011451007e00f80ba834f0ec417981b3071a03d2094cbc9012102ee51385770d7e181c0b840838106289a029c0530dbe1ff2048c26704fa07da025cdc71b92128442a885d01ea11944a78128803f289c00f8747114627cc0048732803f28ac05d83b105fe103451386dd0d9a2afc36d823305be022c04a835515f607ec3ec8a29003e012c38a89b716a2103c04889410d56027205dcdb3144e02ec51389f3144e072c271850106ea057422683df0a9216f419640bb945202ec14481b900be0d6a05dca271c6628a451580bb13e6391c5158431144e006c61f86d5079232ec36d8bbb0bfa02ac5ed80f90c4e367c0838d63192231e445c8a07175216cc2ba805312220bdc39b830b1352069c3ec8ba1011600041ef828d144e26a40d3803b059a0d2c0a7891709d10a366a7835f1b7630745b982b505520b5c0bf8e5b133e0b9436982d10d4605bc01241b9969606e20d3c7d91742017c01240bb944e103451483f5051a182417f89f30116083c1648001025e069c1cc805700aa02ec19941a78e8e228c5138abf00be1afc5358a590a722c7c1e885a90b3e069c4774121944211bc090886a86bf32446b188b902f626e41af42b78a1e1b4415b4261944e181c4f98a7b06de09821ddc9cf144e006c36a80750f120f0a1b7c4e114d50db61798b4b15b50a56592829504150c8649288bc815302a417984d8849b395c72c836d049900ce154817f05ad00b638b8320804700cc011802c856f08cc528424d8116395c72c836f066a1b3c0f781ed06c9059651385770d7e093415b40d5944e181c06a89a714d629ec270887d02c90d9e1dd836687bf222c3f78a5907c10f2e19e883111510f1e19e851b0b15049639687a908f2111c4e5812487870cf41e1888c878b22cc45183a487871f744d484a714910efe2a38800877b2e84049437f939e17fc25d837e8777224c0de42a59372183408383c112220a9219dc5d7067603d21b9c89f0d51077e4d487dd174222c41d1419d8fba1ebc03a857701e622c41d1841f0141049e51083770dc211ec25d88b106e61f446138845079a211c42585d7024e26b44b18041033a077c2ca435b804a03341ad43b992ba1cb40ad882b08e60fca1abc613163d00961ab80248767256c02f847b0d7e15dc4588ba107ba095429c83d0874f175c1a841d788f622c434d81d706831d844b781fe824b106c09241938a8a064a080c7570b460402120c96106cd010628a8040822f284c51589ab0caa045c12042a39b3e1b641518acf049e2c141a0422f91960f0a112cb25045e08921d1c4bb139e21121b4c6cb03fd0d6e3ec888b06d1084e6488c3f185a0d6c602821281eb11942eb88e501e90e6e602823483f72a640fd438f81be0374087438988ca07621c0cbbb0bfa30fc18585db06f90dfe07f80fb01ce1b8412c40f588ca03d21bcc88b094a209a1bac9b711161c5441143738dc227c21b4c9a9067d0d9e4c48bab0bc10d7e3068bc486b717f461f8c2d0bb630141be419392921c5404f88970c6e10b423284630ec2192c0ea8192808f1cb40378477008d0d665dc8a210bb60dfa1a8c46509250d2e1798ada868b358c60c82f0854b2b3c5e2834483170a946dd8911025a2ac460e813380420d040998e450862062a1a1cc79192222e46b18a2302f626e41a143459b762ac41888340868718345e24133860a04ca1a0cabb0e7608b416b820d030b0ad412f8185133d04ce11682b502650cc6567832f96e6) (ReplayFast.packedGroup 6 0x1e3451140a794520bb44e58a2a811f007c51140879106021c5be8a22810f007c51140598bb630fc6168059197a137c5108bbb1752281c15840598bb630b41238983187e15a411a4055944e27cc00a8a2109be288c2bb82b2806f0ed43364019882606b200ac7ef00b227cc00c80151452269438a8a230c0e30ec580822f14b220c441a83790479005600c89f30fde00dc4f987ef0032005403f8a22806f28944e782171445005602a88b3073228ac17687d300321fbc02c8087143e1fbc1cc8a2b05da083c02a82af05b627cc45982d5003206ac01b80151445021e3a3888b13e6288c30389a9187619f40538831106e271c3368bb111861d7c5f38410806f138c445808b000600dc06f88c5016a12a451186c903de07b430389a90c72234c30c860a80ab021c1cc8a1f011628ac17687d3003227cc02c88a31446181c61d867d014e20dc4e38054810f07cc515405592ca1d1c1f9842f08fa104413282ea8033287c00f8a22802b28a41cc80190c0e27cc3f78a1f00aa043c1ce801480b3061c02c808701aa288a043c08f144a0384515820f1c8e324450f805913e606f461f8a2907320bb43e980e31446181c0438cbb17520c2c1c080d7064a05ec2b782c50186005402a40c39ac618344f987d3010e2ea40d486fb177628a44b284311c661fbc6d98a071b3e189c4d4826f068a2e84488832d05ee1cdc11682d7041a0ad45b98c1d1b76044c63c80c281ab27cc06a405594520bb43a58a1f05920e6404580eb050e08a4118812f066a015435f8251016d03ae51483990e3228ba00aca2b14520bb404582c90029038e51481f3145503863f789cb12d1023e02c89cf0c2a30ec5114059943e007c511401594520e64515820f0e960974033801501d60384071838f066a10041fc81530a9628dc0478058837b05fc51141ab82ba1d1c451873307be1404271861b035500765108bbb140e0072010c021043221940de4223916612ec19e8ac08433008416541cd83aa07343384089840a1c4c33c808883e315dc101861308e60c8413541df8ca61de20ecca25018e090a0ebc89b05e9070e51088b10a0a22641f941b38f5e26f206dc91f01d22cd4101894b0a46036a0d8c6d513e2273c47640f193de258c4ea80f0835b212419e882b105e149410c4193934a1fac5744191835a0d3a0bfc01b143d05661138c3f0bb60e6a08dc95712860eba054cd630151040e16882a28203353c65d832b0852156c51484311c660ea45ed8593020e04b439b822d05ae083415a8b73159e24441e0812303e608d461685688153353c37d82a48127289c4f486c3153900ce1da8a1f14560e140068523026e2bc2010c86110c6178200dc01b144d0006513801b006601d40198021144e288400d847b0446136c1bb88b10db6000437489550aa617440ac81de806700840198a270036288402f88ad14560bfc23d88b10db6000437484f1076a19b2019c60d1ac6289c00d8021177217f41228cbb0be61bec61f80ab17b628844568e47145611ec4588db3003e377400086e91752024c21880a91a9e05646cf86270fba0f040838911159e0c4439b8033004205644d487dd17420d845138a21003e000408080ed03a2225c0dc811a806738cc5b982b50066396c4cf8ab11b762f144dc86bf03861bf42b68349162d024e513802114420004514817f1452269c0008a27144222b451582ff08f622c436d81030fba1a6c38a81090a0a024c11f83b282ff05fc00f82890592046c510417f8fba1c54310894903ad05665138a21003e1b6c5848099072102a6513801b144211ec458801f00021ba44568a2b05fe1b6c3f48103076a01bc3b4872f03a2089419d81b90151046e51386db02c90426514875b0e920d02081c01f059a289c51086db05120592076c0e912920e22042c46508150086513801b004201d400f81031c66289c00d800101da04240428021023605644d487dd144e1b542fc895d001212dc11087d70672244c3a8863317f1056600f8ddd1b66189c3068d63144e006c61f80d7065632ec6a784290df6367c083812d0ab628ac72384310e6e31e41d48bdb078224445678b73056a00cc72d899f156236ec5e289b9175232ec3d78a270bf2006c61f85db0d7e08d40f8830a8237007c0458b088207289c00d801f01da04240428021144e01d451385810f5e000436a8361144e0e444a4836902061d2445b41098042055c4c281ae81db289c00d8c3f003e000406b832b0ab6008436a808b140e36cc3068d631bba32ec616805f0bb6055c1c88973130a261c00484f71456391c56c8bbb1752046c2868bdb05f630642cd86270f5e0a6c1b081af086203b400f808b161103b66cf8101021209bc7198d4f122204b44dc8acf0e6e2f145b982b51b762d14019409f870205ea042c36d186100860108001010a289c515800913521f74034860714d60dac4c281ff04ea0c8c45a854f0771021600f808b1611008600f80ed00ee353c63c808b1612367c3138c911b6618346b18ddd144e006c61f8cbb0c0e1f744d48ba101ae22e40108ab11b762f141a189b9168e05bc5d4830b0d7e07c2010c01f1bba36cc31380ed00ee022c0428b091b3e32ec513801b187e000406b80ab17b60f044888acf0fba18346b183c91a9e10a437d8107086200840008a27013e105c00481d8813f0214218801f1bba)))) (q (q (ReplayFast.packedGroup 6 0x5a200dcdb30c4e2f0a004c00902fe288a00cc70f0936075444988248023252400d4009944e00640048a29003e28ac01c83710d5615dc4c38011144a1b541798a1f139e27c43d7812705be022c32980db0f3a1e6c3c481b08073287c0008a228033004451286150daa15dc33986bd0126002450f80390132013c3ee801f14520bcc4e780f113e2006450f8011144a18542bb8039139e021a00cc7af0f4200943c4801905be06c4329879b01b5013e50f8001144500a608e8ad8803f004451280bb130e26144f489ef0022289430a86d5139e1564300895d13fa15dc18a843706e6126a00ac147144a05f41104009944e004451280090c2a00540db86bd0daa1a644c289ef13e601d43ee86f3139e222400c871512920dac0f484b90cc2309c19e8805003711942164019943e022c0088a250f5e01d430a8a2b01260bfc2bb86d50fba273c1e28c3103622cbc1eb878903e2255c397896c802b004451287af0daa18542bb8009145600540b88099143e1f74379815d15b2288400c807704a62cbc0ed401982ba252438a80190022289403a89a50fba1bcc00d8011144a1bcc30a87e31429006e47381b3067a280452440198022289436a86150aee00540b88b950132287c3ee82c9051209c443f859903621c5447340158d7e288a004c011144a1b5430a89a5084a1ab44608009029206dc2ac85770daa257403a89ad07d209ac2c6867a802300545158a270012007c00880190aee018a00cc17f14450046008817f1445004600f8949144e00440148a1f002a007c00c80151456272c00d8a270aee004400f87dd0052287c4608b6304e606ec5da8613013a288a00cc097145623044ae82fd123a110c39689cb144e15dc04587dd003228ac460895d05fa2474513804f0fba128c209806a80330ae445981430ca205a4497801880d7289c2bb89a50fba28ac46080090d3e0dac21381ff0d3225f435383150296127a033c08b074a22cc288401b8036287c0008a228037007c50f8715002226943ee8029002a28ac4608a2700ce2fbc5b188db04e6128c32283db176a006c4a48a2310a2079c31a844313d206e410186c107de087c20984c70b1618cc31686b280cf005451589cb003e00444d287dd1182289c0048a21144605fc5d087310cda1b6c0dd885102be080c2bb81208023288c50f80110001018e51086db1456257446089cb0d4e0c1a02cca210db61272008ca27002a28ac50f800906aa288436d83911445003e00780110df100a60118a22803f007c0bf8a22803f00545158a270012007c51080590052272c0318b670db614ac03380fb0629019e5108203096222c4220883e80c7261c4c685f080b315dc513402d806a30fc65d85690469007e51482f3143e00545158a270012288c00f86070116000446d857706aa0b7c3ee83cf0ca626a40dc8ba100be1afc57f8097067e0f4436e86cd01d202fc01689fa8073289c30a86d50539008e00f8a1e802b008c5138015145225242bb871500f609dc513802911922b62011ca27007200545148577134a1f7450f802314420d545b1827300362ed451381b50d56076a011ca1f003e288a00aca1f002a007c51140158072008c00a8a27143e0d542bb8b6304e6288c02f81a6802b289c50f82ff002a0e640bb88da804700e43558a210072289c50f83b1081a0bfc2bb8a23003e181c36886bf071a278c4f789e912e6261c4be892101ea026400484db17ee2e840518203091e1cbc38d82a7023e008a01cca1f0002288a014c985131617c2013cad9162a07fa012ca2101e6139a011ca270db6143c23a8985142e2b6200dc8490ab9000e0018a271446181a001c087004621f45118883003e015453d8a2709c21f94514843118f2006c02c8157185a137c17082471306023403c85db038a30fc06582ab0006353c2b981f7046e32ec2148593049632445128e33175209841248e47004a28845038bbb003630fc6a782d105d202540c48720804b09ec6d9830f05ee1cdc6dd8c1d16e6087416b82b50419008e4e58a2a8007021c00189cb1455000e0538087011e273c512887d1102220c438887700aa288c53d8a2709be13843f2805f0d7e15dc2878a290cfa07941cb80b5000a00942548b8b06ba000c514839700aa220c51384df144215dc02f82cd110221c443b80cd0422080401c809504da00a414181d100461cbc392806702e62be40414003804e01ac1008003012a23bc2e183dc804f26a42748a52804b021c04780a71446289c43e888314f613843f28a290aee19f428781e5016a0e5c35f802505a6009c10883d909a226ec1df8400804f00940438415011e273c51280a71446289c43e888300aa29ec27087e5145215dc33e850f03ca02d41cb805f110221dc0138063073a030a013ca27004a0b4c02a808f014e288c43e888314f613843f2800509be288428785770d7e017c04389cf144a0b3404c8335040202e415b846702760cb2002ca29072e289c2bb8a230d7e00141a68547135220041ab402590fa288c441808f00aa29ec51384e10fca28a41cb85770d7e017c26f80a7010e273c5128415110221c443b89a900fe1f040618025000a0d343098026804b2884166888301320cd405c803904020adc01240c3953226d439783e2816b01542bb86bf043621f438b8239017e2ec2053c087011e21f444182f9014e) (q (ReplayFast.packedGroup 6 0xb8c4a5839f07260e646a78e3101c22d5c03680e5144a324409681c111721cdc5a3806313720ad4133830f151900ce510847b0db622c403786290066038426b8b1481a31664007842f01a200342fb8a2115e211ec260866c822b2e2439b8063056a2dcc567811513722d1c63c88b8819f0bb406740a7820e0f04053411584ce0c3a082c05500090396313829a81bf1eec4ab8a60817301546ee40a7922202760968acf0055012e50f87f9083616643e340058012289c35f800506d6287c3038a6b072224843668a210592012c223841b144e287c04589e913de1afc2bb80bf00f205a2025c60d1ac632ec0bf8c3f185a091c2ed8959144e15dc35f80050ea217cc37d81f917b6181c0788c1914d627bc1c886cd143e27cc4908a210096029c7198a07177602746488a2b1c8e10c40978ba9051d029e3068d63197605fc61f8c2d048e176c4ac8a270aee1afc00287510be61bec0fc8bdb0c0e03c460c8a6b13de0e443668a1f13e62484510808b009636cc1788a071bba2eec04e8c9106d604140f18ba91c8e0a3c08a80e4813b289c0bf85770d7e00143a8860d1ac632ec61f8c2d048e176c4ac85f30df607e45ed8c9106d6017c50f8a291c62102c0428ba908ce15a401f8c190002181c5358561124227cc5108bbb140e022c14782c9017212840f180df1c8e2e2409740058002289c05384d708f6136c2bb88b10c0e1afc00289a702ba02144a48545013a11342d183f30e3e060a002c17f144e029c2bb8aad08f622c426b84db1276001451540a7943e000c50f8099059204ec15d80a7115e0494099817f185a176c63c802c826704cc5148a270d7e05fc2bb8dc71b92012c150829f10b2217c366831514ae27ea099c1251c66029c04c817f1b66377461f8c2d048e176c4ac832b0aae15a413f8cbb17b603e46b18c1905e204b40998ba9143e05fc5108a071776176c6168cbb187e31e408841339c66358c1608bc9061e2b3c01581330c1a287c13c83c505a104ce6dd8ab1026504960538a270132287c164817f144236cc6ee8a07177630fc61682470bb6256419585570ad209fc65d8bdb01f2017c6b1840b010a02b42b081e31752119c2508e470a1a02e460c82f101be2e2408a8c79022104563068a1f1ac60b045e4830f159e0c4439b8063056a2aec5588dbb04f20f1416840a7944e026450f82c902fe04ec15d87f9144236cc5038bbb187e30b412385db12b20cac2ab856904fe32ec5ed80f900be358c053815d081602140568ba9094204e42868c9118320bc414780e4814f287c04c817f1442045451582c902760aec3fc8db31bba281c5dd8c3f185a176c2b48a291c660bb41248125025a00ac5678911014e31e401640a782fe045451582ed197630fc61682470bb625642ab856904fe2f6c3068d631832099c4dc80a71a9e0ed4066413b943e289c04c817f144222cc6d98a07177630fc61682470bb6256419585570ad209fc65d8bdb01f2017c6b1813b010a2ea4250850d18320bc40728c79022104ee50f817f144222cc08a8a2b1b6637745038bbb197630fc61682470bb625642ab856904fe2f6c3068d63145238cc1768249024a04b40158acf12221f7405383b5019a353c5ab826713722ea428640e59b6637746b182c117920c3c5678311143e36cc1648ddd144e15dc02f860d134e102c04280ad1292158404e81e308ce12842ec85d51c8e02e406f80e517121cdc03182b515762ac46dd827905a21f7404b8715067a1ddc3b688a1042a102444641398a8a269c51386bf0aee273c59c81ff140204fc1e68c08819b0e5c1c540a7997605fc61f8c2d048e176c4ac8557144e15a413f8bdb0aee18346b18139144e32ec0bf8c3f185a091c2ed89590aae15a413f8bdb0aee358c0538a270aee017c06680f50eb6305a053c1b1192203c460c80a717520a3a09ccd4f16ae099c4dc803f135a06c2092cdb302fe289c61f8c2d048e176c4ac832b0aae09fc65d8bdb01f215dc3068d6305360d145ab803f0fba353c36a81b1072e2bf43c44115944e017c4ae8447024a285409f87c7087900ae7198a291456391c2188120800b289c26b817f08f62ab426d85770da222c449d8e4709be27bc3e8860705d637745d48d63197601ac63c8c3f185a091c2ed895907522f6c2b48235183228a4176843104ae017c719860d049204bc09c8111177213e46d9829b025a1cdc03182b516e62b3c488826713721f740ce802b1a9e324408a800482732f44275851916ca1c7c42b83fe825f377430682c1052604b439b8063056a2dcc5678db3061d04a66168568824f212c4e18c26811304b404441218e6e0482044c73701110486197806281130cc403140618fba0224030411f83be287a08ec3b90645012e4f1804a821f1f7445883a281db033407640f182fe068204dc17f01ad00060008a1e8047181c011809a80c7018c004822c81d7222c09c40e381fa03a407f88b311190386514834081ab20a41e540cb815e076203bc2f900ed030e0bf82128177273c0c740b5939e2a6a053c1290581028e11d8a1e811f287c148408993921b544f485cb09e20b1a043c19106a5020e616815880c7018c16b4079916621d415c4077876a0e2a005cc79144605fc61f800a80d731e4511817f187e0a02031c20d0011013e2eb8273134a022431b40399162134c1e2401f8b16) (ReplayFast.packedGroup 6 0x17f40fc8ba917b600ca010c17f003e2a941da8019000a26a45d083610c4e289c0068d4f0c0e02e46cf8cbb0c1a30fc6b188df05f21d845148e3307321614010800502fe00346a78d9f1976183461f8d6311622eec2fe8319005e0f045ed8c79075100be65d817f187e2eec2fe832b08521bec513860711be1d8471986270172367c032812d00562b3c6d9891080430f7421789890e4a00840ff832b0ab6060421486fb005e05fc5138c3f143e02845d4830a805f09fc5ed83c100ca04b40158acf1b662442013c60d1ac632ec6a7817f187e273c1e484290df600144d48ba10c4e367c51383dd004236cc055810717b60f044888acf049e03b4015401f803200144d48ba106c2287c513808b0c4e00347238d4f0c0e02e46cf8cbb0c1a05fc61f8d63077a25ac5dd84730bfa0c6419e833f065629241398ba9085212a418586fb016e03745c6827f17b60f04032801f11be1d84719812d00562b3c6d98910803f32ec6a7817f187e0cac21480050c4e367c30689cf007e007a00cccbb004e2f6c00c402782fe30fc0108a2700ea02aa00cc0190c1a358c65d8d4f02fe30fc010832b08521bec0028a270c4e003400b80b91b3e0f04032802719221b5405a854d05f219b40178a270b060f52017c7611c6604b40158acf1b662442013c0051b3e18346b18cbb1a9e05fc61f8021065610a437d86270782019407389a91742003472380b9005e289c313800d002e02e40bf839905da25943e98b2b1b66009a017ca291c6228cc096873700c60ad45b98acf1b66244200cc17f0042001451389a91742189c00680b9197630fc34d8019192202ac5ed8db3004f00146cf860d1976353c0bf8c3f00420cac214816f1c8e287c0548b4717520e0200cc0ff01ce289c30389cf0daa12e412c400d9a9e005c00289a90172367c65d8a270c1a05fc61f8d6312ba01fc4f789e9008e0064010832b001a10a44dc86fb178a009c07d80ff03fa05e41cc82ed0c4e07847198031142a1f4c1918847109600bc6d980ab00e2062a018ca270c0e001418f88f90a9e26a4023807f13d227bc0188a2702fe12941918847109617743414031944e181c18f89cb0d3e05fc4ae87d706c62cc423c81d30e7a23543dc858b03b9009e0028017004e289c4d480470c0e00c400b8a27001e01fa018ca49094a0c7c4688363142a074a007ca2713d227bc4ae8607063e0cf4163890908e6003a013c9a917420d82010c17f187e00c200ccc5118a6258401085e51492129c2f0836100322ef2006c00513522e8451389a9002e011c0068005004e289c50f8cbb02fe30fc09f88ad07221b5401f8ba90615009e2528a2700fe27a44f78607197605fc61f8a1f0ec622d4352869517520c2c01f89cf0ab2198c2dd826b0cd62c2c219400d935232ec513817f004e051c468800d0aca00fa013c69f02fe289c3eb895d142a07fc1108ba908f2009c36d8a08808f242c4838454802f289c2bb8016803f36cc0544017944e28ac303831f144e28ac3ee807f13d227bc34f817f12ba234400f8a2b11a2289c00287dd00fe27a44f7817f12ba26a43038a15094a292439688471096005c5158a2702fe153c59884bd087d005e0ad811d058e11cc00b88b4803f007c23d86db15b22b1c040890514822a8c50484f30a06135200fca2b118228a44688a27000a1f7403f89e913de287c011808b0d3e05fc4ae8e45135202e43968ba1099a068c00f817f1456257451386d50ab20884284826b032e056a00fc04700ce0f14598842f0f76007a023ccbb02fe30fc5dd85fd01562f6c0028627065623047198d9f0c1a358c6a784290df60f04032812d0e6e018c15a8b73159e36cc488403387020c2c0bd80a8805f289c0bf86d51829009e6488cbb02fe287c006809e802f1a5419b400f944e05fc2e486930b9900360bf8c3f143e2ea41854005943e001408282c9001a28a40078629002e022c0138a2b00d2036402580cf020a0014006800f14520e641c1402794520e64517401782fe00140068a29020a003c51386bf0aee0e643038a2108f61b6c4ad892109ae22c449d8a2b05da0e0a007ca1f0592289c09b81310636059415e8b74801b057400780af001a25740138047144100360078105000a287c515800d12b6289a006ca21001a1afc513400d805e003400b402f80da289c2c18749129215c423181c70f91009e0828001144e287c04582c912ba22b422481e314421fe423c83870575005e00b820a801f00044d38a270066009c50f860d020a003c6d9817f187e0c9465d80d718f2095c1d48bdb1ac60014513800103c628ac14582870416353c5ab80e50066391c0368a9100b207fc104858106363244045828b050e082c6a787191b66377451783991c6204b40178114804f288423d86db1162009c05e815500a20534101806d81da289a007ca1f020a0b2415e800e80b3289c30387e2801f287c08282c90b3200cc513800103c628ac0028a2108f61ba40074027804e2882007ca1f001e289c0bf800d11d62bc404c866d076a0162019ca270002078c5158a1f020a0b24002871f0f6e0344388871f144e00040f18105000a0a2c143871900660414143800505161c646d980010ff203a407e8a330e221c7c513817f03c6391c5158cbb187e0c9406b8c7907522f6c12b8ddd0c1a287c6b1808b08a61bac517820b05b6))) (q (q (ReplayFast.packedGroup 6 0x1f745d0800d144222c400b8ddd02fe289c36d847b0dd21f3c01383a112ca01dc51483fd08aa0fbc0df882d0ed6117a013c17f000a288423d873d144e1b6c30388b10dd20bac4d487dd17421f3c4b180270fba28844588b2f06ee12ec1bf81270081009e34d8db303ae00860028d9f0c4e18346b18cbb02fe30fc5dc85fd0656353c21486fb020e289c3038a2117521b6c23d88b10dd20bac4d487dd174222b47238c9101562f6c1e080a9122200cc5678aff17a22f3c0868073049e00ac275851f081205544224017944e1afc2bb801707a2017c0068a21003300144d4847b11621f745d083dc802f00345108a2712b614e400b805f0e4a22c4194845f0c9a0d8200bca270db62b6423a400d8fba289c2bb8a1f0032031c00680030be90036002800d002e129c0bf8a270d7e15dc00c8539163e184c38783d10002111c0138cbb185a091c4c185db187e156c094827f17b6025c4d4805f143e377404582c7067e124401080e30f4900660bf8a27001a017c0028017094e0d845d484a5187e30b41238983065632ec2ed855b025209fc5ed80f9143e281c6cf8a15003202b423c814512b638cc6ee8bbb0a1a09bc313896b00ca2574096802b159e36cc4884019802e129450a81ff18f200146cf8cbb02fe003461682471306176c61f855b144e0004094827f17b600b4137869f1c8e017c253836117520cac07c8a1f140e189c3928065085e117c45180391776377408881130205005e5d48017001a001451386071352025c013802f0a7228542a28e33149205fc61f8c2d048e260c1958cbb0bb6156c094827f17b603e435f857700be367c3068d630032059c1b08031007600345138607006205fc02f816706c238cc61f8c2d048e260c1958cbb0bb6156c094827f17b603e42bb80051b3e18346b1888b1bba00fc23980f50eea353c1e08b571372189c4b58bc5050a2574601809c807f289c006805f067900ee137881d063a294c1028479028a118c2ca8ddd0ee2189c4b58d4f00ca257401d4019800a0034513805f012e009c4d48019149100ee4dc812d178a243c0154031944e1afc0bf85db185a287c5038cbb187e03c428681b709da2eea017ca49144e1afc2bb805f07a2190c0e5889302c1006619e82c708e61ef41a84017800a26a4524800d004e289c04b86bf0aee005c0188a1f140e003400b8e33000a289c4d48a49004e05fc61f8c2d048e260c1958cbb0bb6156c094827f17b603e404b86bf0aee017c6cf860d1ac6222c5658ddd1752006413786270e820a6405f884900ca1dd43668315005d00c640e831d00621b3405f40319c660014513800d004e05fc61f8c2d048e260c1958cbb0bb6156c094827f17b603e404b89a90c0e1afc2bb805f143e281c6cf860d1ac605c457f8ddd09ae2eec5d4850d04de189c5d0829900ca0c543b8802f825a353c021802a804f289c4f786dd0a1d005e00289a91492289c02f80850679003e4d48a270c0e1afc2bb8a29035e02b438a87dd129215143b084a50b8e190c0e6816b00b9003600087dd02fe30fc50f800d002e015404d855b01160e9445983a1197628bc2bd8027144e181c002817f12ba01fc0b4831f0f8e27bc4f4800f108e212c47c836300622cc42ee84a515ae1d643ad86af0329009e0138bdb18f20ea2013c00d0742005c517857b000a287c02a809b01160e944598027192202d403b83ba804f00341d080b9002e28bc2bd8005143e015404583a511660b0c01380b500ee0eea013ca2f000a189c6d98a1f0116281c6cf8027159e24441378ba900662eec064814f0d9d009e7238a2f000a367c6d9860d1ac6028c37d8627020e0b8c50f824f0056093439b8063056a2dcc718871513522e844598a1f059a022c01d8a270c0e00fc4f78027144e26a45d0860712f61afc07685450c96053c01789170331009e46f80e311ba236435f80ed029e009c309888d0d9e1b3433788ba807f1c544d48a270c0e196c289867d11ba23644e38026806732ec0bf8c3f0181009e4d48a27012e053c06f807c803f2b3c013401982fe30fc2b48cbb144e00fc620850c801b00346a78017000a26a405c8d9f1976289c306817f187e358c3138019003e006400289a917420d8450f808b0c4e00347238d4f0172367c65d860d02fe30fc3a4847901362ea44b5832b0ab610a4019874908c222dc4a58a2701da25945144033867a0cfc1ee8a4904e622c4254830b016e03745c6827f17b636cc0548c790469007e00f820702b60c8c04d8473065610a437d8033144e011c02b80ed1451011e1da8af10cd900ce01980ed144d00ce5148e3307320bb43e9806101562f6c6d980a6803f006450f8005144e022c4d48ba1002e05fc61f801f0e8a28543eb8033076a19b4176807a806700cc03d839905da0e0c0a78151005e1e2436d8ba9061500ce0bf8c3f0136156c65d803317b631e41d440338c1a358c65d8d4f02fe30fc04d832b08521bec00c8005144e189c00686070172367c1e080650042237c3b08e33025a00ac5678db3122100be101833d0e1e02ca010c0051b3e183465d8d4f02fe30fc04d832b0852189c4d48ba11c8e273c4e389bf004200fc6d980a8804f093c015402186ce2254120401f80320014313800d1c8e353c05c8a1f1b3e32ec306817f187e007c5528021139e32441e48429004e22c45dd8db3048a) (ReplayFast.packedGroup 6 0x5fc3038c3f0db600346cf86270d36026c57f85db09b6265c00b8a2b1c8e019200bc36300a100360018a1f05be022c22940099446001c50f80030012005c5158301060628841078e4702fe30fc01a800d1452269c5dd8245175200742ab8237000a181c71882f905be022c503804d0282096c5b18997033e1f746cf800f112e0b3c6a7824107a6018c024827f005a071401e859b0256007c0458b63169a18dc1b2884d02da24c200bc60700120be4028400d9446181c00482ed14560be402840098006287c00c8bbb048a2ea400e8557046e28840458a07144631e40bf8005075230fc65d803517b600240108141132e367c0078d4f034a19b42c981230762005c012800c8043002451186070fba28a438a89a70086018420a8a1f000e28a44d38a210116025428785450466029452881168013008c51580270006287c00380231c8a28ac5d4801d177609142ab8c790752288c65d8bdb02fe30fc01a8237000a181c51082df0116281c0a0825b132e15dc6cf87f91a9e164c00481a510a204ac02a80511c66008400f402794461f7402240238006287c5118a2101160ec42bb80230282098c5b181f301ea225c02f81d08047001c50f8a230762288416f808b012a1f740238045082a07ec57d82330a1d007e0298019002e009404440199bba000e0018a26802b189c6d9857303ee0a5c00c4011934a1f7401d804b14560be41d8866c800f001c0bf8a22800f00440038cbb144a035c00a85db187e323c01a837c802b2d1c3158a228023287c00a8a29134a289c5128615139e001c510808b003e1f74030803905f20c5c33683b50daa15dc3c48011059a01e40d84011944a289c30a80151452273c00f87dd007628ac4d2803905f219b41d88001062e1c54008401f802a007c0078a22802b007c5138a250c2a273c511800113521f74189801514560ec40f98026802b000c34f80148023287c5128a270c2a273c00180071442007c37987dd0076391c4d2803f19762eec1228c7b011a035c134818d17b6024c36a80751b3e008c56b8a150052225c322804f0022058c32f813d0406046c246867914fd00a650f860d1bba2d8c6d9862700cd008e0038a251442239c011401f944a007c0ab8a22803f287c0038a21144e022c0a0801e8047287c4a4815d0116273c3d787dd0e2a0cf41b08203184e038c25c889b023d007e0008a22800f287c5138007003e008c04581410002288a011ca27144a03cc51280291111007e51281571445001e5138a25139e185400386f30046289c51284ab13de007c2bb86d708f61f4403a80070de6185404989cf12b601a43f584b5184e0f1c193402389b6135c034401f800e289c512801f095627a44f78a25003e18544e787af1462111442988ab097601743ee802b064e1cbc38f84fb0b82169409382f9008204d40438943126d007e26d84d700ad001e00f8a250c4e36cc5148d9f144e000c6ee89cf000e00cc61f85db02ea28ac723837105da0ec40f98065004e31ea00fc0011445000e0018a228033009400f4003943e27cc0018a6a802b25740038577143e289400a89cf0c2a26b42ac86d5021601d451080190c021e7c04583a501d6247a004c009004501a6004819280cf0024054406580120402031c0090175018600481c880bb00240f5405b8012078a02cc00903c1015e004811880ab0024224405180120c7a026c0090cb5012e0048454808f002410b4045801201fa021c009189100fe00489c8807700244f640398012264a01bcdb3061d00d61d58a1e805f353c01781f504f500ce00380d680632aec39d818500c500be6a7857304f6001c168402d992200ca013c347144a17e436a8aff071a03d401388b305be288425d80cb09b60ca407b4027944a17e436a8aff0132309422580eb144a17e407a819b1759008e0038c3f0bb630b401a832b197604a4123855704fe2f6c17d8577143e288c63c80230c0e26a435f805f004e37744cb88db0b36022c16f8d4f0ff22d8c5a680eb08a604ac3e082cf1b3e014c0168e33005e001c4d48607139e1b54189810b0f3e036a017ca2519222f2c6d989cb0c4e0744189818b01ea0eb417382630d460edc0e0402d91820214240402b944a273c30a88ab021d009e2ed802c804b189c5fa4021808a39641bd88f701ba294402680d280330b7c4018a20802f189c032400d9c622b3c17b8e45145628a471884c90241001665d8429011e353a000ca27001a28843a68a2702fe00042bb800d14421b6c00c847b00be00143c489a90fba070a000c019002e1d143a48ddd001a009c0008005135205fc5138a210db611ec6d9802511621f74374825500de2e8438f802116560bbc2e540278032005c006800500021f743a287590eaa26a40bf8a2714421b6c23d8b41104a12943eb8a1516562b1c2e5818101aa115200cc0170e8a1d246ee800d1442289c4ae89570f2a28ac6d980010d361f7412a805b003200dc01082ed0eaa042200cccbb02fe30fc0068bb90bfa005c3ca8a21000200143ee805b01562f6c12285f30c4e36cc4ae8e471bba367c306800f018625941cb80a8802f001400089a9002e37740bf8a27001a288436d847b11621f745d08019001a2884513801708f6031c05880c508060be401b40198dd2009c01587cf0742259451485430a7a006456c887904a900ae00280011352)) (q (ReplayFast.packedGroup 4 0x269c35f854501da25240e74007800a289c0018a291446181c4d3804c800b289c00486db000628a417c88c1119623245158ad90762203c21186bf1445000e00b8a2b1446289c17683b10aee000c51382630cda03d402f84a08007001c5118cbb18f201ac0088c3f144e00345dc82bf07522f6c0048017145615dc1d882ed0016001400a86f1019a098c1d6866d00060e546a780f5185a017c04182d905ba04ac2c982230d7e07040078c9106b2004a00ac019000e288c5138009002232ec63c806b187e00345dc82bf07522f6c00b8a2b0aee0ec4176800b000a0334131866d0006353c07a8c2d00be020c0958593002a088c64883588027001c50f8019002e062451582ed134a1f74513800900221b6c2bb842309ae136c3b0804b082a2a64077805719222ea42ed800d177232ec1d88e47187e004c0488037159e0c44018801b019a00ba001c00300121b6c00b8a2b0d7e280c229801c802f289c00486db1446181c1c884db09ae005a008c17f1445003e6d982f0801b287c00f800d0116288c30380210282003c008897b035d008600489a70c0e1084026805b05f223244658a2b15ee0ec4407401f943e000c00682df0116288c2298059145600761768577076226a43ee826301d607cc07a805f067d00360018a1f003236cc0048a2318f2) (ReplayFast.packedGroup 0 0x144600045138007159200140018a291446))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040000a0a0000000a0001000000004000800084004000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040000a0a0000000a0001000000004000800084004000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040000a0a0000000a0001000000004000800084004000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 74, 86, 91, 107, 122, 156, 173, 175, 205, 207, 213, 215, 234, 243] 0x8040000a0a0000000a0001000000004000800084004000410000000000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
