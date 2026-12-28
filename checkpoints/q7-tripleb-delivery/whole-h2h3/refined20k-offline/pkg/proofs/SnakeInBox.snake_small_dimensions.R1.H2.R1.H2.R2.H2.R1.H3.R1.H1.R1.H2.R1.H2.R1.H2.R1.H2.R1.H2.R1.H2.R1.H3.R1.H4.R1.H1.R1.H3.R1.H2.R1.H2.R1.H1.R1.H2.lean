import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1706d929e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1171bd)) (.fork (leaf 0xda1a432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2b44682d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161bf)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b7)) (leaf 0x1101b9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14e8ec)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4781f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c6586b)) (.fork (leaf 0x110197) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a31461845)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x18c7112ae)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1181f5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x17a2e45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca592)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf61742d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023045f8a1)) (.fork (leaf 0xda19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bf)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11018f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae35469853)) (.fork (leaf 0x10a16f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x152874)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xda1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17a2b45282d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x185703604)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1822c457891)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1578fe)) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1686c9590)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023045f8bd)) (.fork (leaf 0xea1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xf21642a819) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bb)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10aa13) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e72a2)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x10f195) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x102139) (leaf 0x1de39c63867)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x184f022aa)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b3)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2581b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa25449815) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb594)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf61742d81b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13623c45883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x105159) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10f1bd)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1568fc)) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742681d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1622bc54831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15787e)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x150870)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf616c2981b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c929a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce35c63847)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19226444809) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1646c1580)) (leaf 0x1822c456891)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2b9)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x10915f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(start h 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x18ff1862e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea19431845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023e460881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1696cb29a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x101147) (leaf 0x1da394668ad)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1528f4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4f01e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13625c49883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15687c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca29a)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bd)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x115195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43d86d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c53867)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1857032aa)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21842c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2b5)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1518f2)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x12622c41803) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(start h 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14e86c)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2c45688d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2844f89b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742d855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1a432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xb614c2581b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1161bd)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea39471865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x416a1afd06903c641aa1aec83b107207321adc9af06b505fe0bf81cc86b726b40e641f383e62f7a1acc7c317b90d5e27d8c4909f90cce5f5822306650cde4518be285830b045f443338bd6175a198c8d1113d0cbe4d981cc865b2f9c1958c4b07390cae1d08be6813f027c5f043298ba62faa193c33d066e072a04ac0950da22fa2192cbdd0cf61fe43e541ab93c606ac4f4432383ae20ac3b5876286432dcc5ac431f97c205a4143431d97be1e1c3f3431b83ae1dac3b143199242278a18ac9eb192227a2187cb97132a278a186c1ed17bd0c2e53a8a7703990bbe5cb8bea85db28fc5228bf685d7183c5f042e393e20b8a174ca3114562fda172c3d907b6072a160c2c113a60b8e4fa81d085c31e1c53b876285bf2f7c3f88c810fd50b7608d811d039d0b2e4c9899703990b1e5f0828718620a0a160cbe9139e06b44e942b787a20f340e542b587ae0f540e542b3874e0eb40e742b1a116426a107c20f1d8d0abe1078ec48557083c76142a7841e3b02150c20f1d7d042e0858ddc853f042c6ed429b8216376214bc10b1bad09f60858dd483cf079c6e7427b83ce373213cc1e71b9509de0f38dc884eb079c6e341f183e236c2139c1f11b5d09c60f88dac84df07c46d5426d83e236a2134c2311a9d099e1188d4c84cb08c46a5426384623522130c1631a59086610c8d1c84bb086468d421b8436343a119c21b1a19080667f8233040233c212bc23319d9094e5e9891684832f5c377423f97a61b4a11bcbdf0b1608d63c087ee84531fd43b887c8842f3b644918eda841f3aec0008ebc840f07a45ef41fd96562f7c02b8be683f329e453d81cc836b06d43e5405b86de016c1bb41f19b4a075c6d341e79b8637140bbc78d17be05dc5f041679b6630ac6da410b9ba207746e94101820235ea005c00b1b1635ec0b3800b041208c46c5810b1a7e353c6b0800b1b1a35a46b941679aa6308c6aa410b9af634d460d8d36801708d408582311aa208246a182291a660864691816703e207e40fe820703ce002c84c90971965002e0058cc083cf079c6674207841e33620fec20719cd07e60fe8cf683e307c46834167842e3452085c2310412058c10c821b1aca359c6a98d551a9e34fc6a08d351a5e3474687810b040207e46778cf119d6337c0b38cdc821733fc67c810a846b35a46bb42338466336c0e98cdc846707e466f42319a8a07646a3420982c608a46984163846208cc104820103f234046818cfb19de33c46758cdf02c63372119c21b1a2108c610c8d1e845308a410d82171a2508a610c8d20843734240018d0a8433345c0ea8d18842f07c41048d0483e307f40f88cf483fb081c0fe8ce4840f083c1038cd6841f083c10b9097212a32c210bc00b197d083e0f38ccc841307c41008cf283e307f40f88ce283fb081c0fe8cd4840f081c1049095212632ba104c00b1979081e0f38cca840307c40fc8ce083e307f40f88cd283fb07f41009093212232b2100c00b197507f60f38cc883f307c466881f903fa423c8468ca883fb002c65b41f983ce33120f8c1f103f242448478caa83f3002c65c41f1998e079e5ea8cc280172f4465a4009801231b400541e5801231ac00541e3801231a400541e18012319c00541df8012317400540078012310c0054005800a301c00341dd800a301400341d9800a300c0034003800a3004003400180022ffc00141d780022ff400141d580022fec00141d380022fe400141d197ae2f4c5f941cf97aa2f445f841cd97a62f5c5f741cb97a22f545f641c9978a002a0e3cbc3001507165d5800a83672cfc00541af966a002a0d6c92f000d06ae49480068353249400341a791fa000a0c7c8f9000506363d0800683171e6400341898f26001a0c3c6ff000d061637c800683071bcc00341818d8a000a0bfc6c3000505f6360800282f71af400141798d6a000a0b9c6ad000d05c6354800682d719c400141678cd2000a0b1c6670005054600386650009052600386610009051e003865f00090516003865b0009050e0018659000105060018657000104fe0018655000104f60018653000104ee0018651000104e6001864f000104de3228008826b18fc00441338c7a0022098c63b001104b631b80088257186c00441298b4a0022093c5a1001104262ce8008820f166c004410589360022081c499001103be199800481db0cc400240e9865e001206ec32d0009035e195800481ab0ca400240bd864e001205dc325000902e61918004816f0c8400240b585de0002059c2e9000102c61718008815f0b7400440ad831e0012055c18d000902a60c58004814f062400240a5830e0012051c185000902860c18004812f0604002408382fe001203ec147000101ee0a1800080f304f40004077817a001203ac0bb000901ce05c800480df02dc002406d816a0012035c0b3000901a6057800480cf02b4002406581560012031c07900010186037800480bf01b4002405d80d6001202dc0690009012e0338004808f0194002404180c60012016c061000900ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9e212bcddf1bc908ce119829704ee09bc6dc42339bbe378a0f6c26303da133412e823304ae13722ebc04317b1123e7d5846f1f5106962478be68347068c0d280a908cd120e0ea809d0905052e0eb819d02de052a25ecbdf0fea12f203fc1d5010a01fa272cbe311a213922eac1d50182027403f43bf96e20efa24bc1d707c10df624b8bea801300241be422984522f72170c1d705c1174e2c38009090a18bc32345d197d6175c62d85d287730ee408a432394ee0c8a2e7c89f17c502fe0ec80be8b8f1fac5ef45c38bae2faa2dfc5cf17d516ee2ec8bea8b731fbc5ef45b78f962f721ffc3ff17d116d6000890083c7078c5d841e583ca18e207bc0f717b116ce44e8be28b6327545f445ad93a22fa2120c09f04810bc600082f08b53274c5f445a783be29622d2c1d702950ff61fe8be8880310045f4440388062fa2203c40717d1127e0ef849e8b4707743d245a183aa01fa07dc0fb17b103ce0798bd881eb03d45ec40f981f22f622cfc1d3005d0cd60028334832307740c841e183c2169a0f5c1eb17bd07060e08bdc837706ec5ee4071800601c20dbc1b717b906f60de8bdc837f06fc5ee42e783ae1d8a140c28117c10a0e1418be0800f001c1734285850a2f821cdc39b17cd16763e38bdc8b371f245ee45998f862f722cbc1e5177d0e8e1d18be687330e645f3459596b62faa2c6cb5f17d5162e0048bc68b0b2d5c5f5458191462f8a2becb6117d515e65ae8bea8aef2d645f5455d8ba22faa2adc1d50d8d09c644f8be284cb226c5f1421b8012191a063c271018e36646c88d8f17b2048a063c26517b235a46b6821b1aa6031c6aa4551913a2f8a0dcc1b917b90d261a483510395151e06880cf0395150640c82e284072f7c0b4820303d514d670987fd1c2914be2b0857516562bea295c4ad039514a65ec80c5024203d211acbdf0fea08d2293cbdf05be12dc3fc81d08a4b017c0e745239656148657d8c9315e5137626e8cfc86c30d8482f451f86c24172132c2651b0913362668d2883db07b469c451b96462bea28cc03d00c20dc228bc33917cd144e3f48bde8a230924616824c8a1740e4596903a8a130574056824a875f3cb41d78f2e8a0f3dfc4fb8f808a0b0dbc06a83708a070adc234845889e33a841188e9e88b7114460f845a81e32f640798c1d01e113a6468889a89cb1c4444d44e186ee302c1b944df860a0ffa209c2e50bb50efe5b98b7717d20c1427b439f860a17f427b42db93e627bc5fb4267860a17a427b42618b12065c2ab423197c60b6c46a8bde84132f7c595831c83e3058421e41e7882627dc5f44167873e2f9a0b1c4a90ac213da085c1d30ce504064cf899b039903fe79683bf1e5d002e0b384df0216079c10c8dc103e2099c130800b02c608241188da11b1e368c6a98d6901fe354c6c78d2501a62f6207fcd2d1a8204046a98d8f1a6a03fa080cd4f1a7a35346b18d730202361a130c2611aba35a46b842679ad2099c6b98d890016368a26fcddf1bd1059e6fe8dfb09be37ac0b38dec89bf08646de827b053e09ce6ef8de6843309cc26f82651b1208641338d7489bf367c1328d831af636746c88c251b1d099610c8d691ae1086e1008d58843308041308d5e8403099426f84e10432086c26e820089c3133469544df83da34ea26eccf900b233ea26dcead000e3aba26ccee7000a3ba226bcbe71dea0d3c77b448b9f72122c7dd44d5a05e15d4818436186c2416c2f6905886c30d845f544d3a0f6079483e4269a1060024842426784c2358c13481ed041234fa130c26709a6133413044d383da34f2266cd2517b2024c693427f84fe2f820f6cd35013e34da0f4cbdf03d2020c0f644c183b2073a25ec7810fd912ee51d8a3917ed12e6806852f201d12de5ef841703121faa25acbeb16ae32645af4287850e2f82259c5d517d5129e5f58b9714da2d5a252ca6514ce0732250c7c517b9127602983988937087c11081ca892b0ddc02d84ff09ee03b424a449985ba00ec07a449796de29745b04495814e073a249c55b0aca2fd2248c28b02b20932244c2dd039e00ec07e4483844201fa240c563095613da23dc4bf097a072a23bcbe7073e0e8c608447397d2244c517899d16de117a233c2b306e1117e4e78be8889f0a340e7444d96222c54182836e889702440794449858a2272221d00d15a6403a21fca09141a074221ec247182a092a20bc7e717bd016602c8be686132fa420b85f106120ff221acf55137a3d5a218c81710262fda216cbdf17ce0e442c48369073207a405c8083039d0cbe4da832e88532f8c41c889c806300c45ec4425927607321b0d05920b60d845ba8be8883f24f453c8af4883b24242fe83fe83df30bc0f7441b94e229bc0e6439d873a2f9a20ace191c5d0a4673282911ccd10365cb89ad080b24841fac9ed18ea279a1f9c9d717d10cce254833287e317cc12543ed8a6a2fd21f0c76d0ec508de2c4823687bf410c0f0904487970b4c08b43c983a224344eb43bd948e0c521dccc1902210e9622a8c5708a10e867a88f66872f3f1c0ef8fc8871741941c54393895217421c8cbe70b120e721afc35f20dd0e2e1af906c86d70dac5f443238f0e0c8a1becb9311ae2f1a0c5cbdd0f8a062c3e1437b904a1d8a1b5c403189210121b4cbdf0b120c321b3d00d0a4a403a1b2cbdd0fa61f121b0d0590bfe)) (q (ReplayFast.packedGroup 6 0x936045828d04991be60af86f888972f6401f847508951b6e2fe86da8df300fc2b981c28dbb2f8c13885810e1a0d7231fc50b200e1b7431f836109161bde1af851f07161be2301c09117b1002e36486030dfe37fc37e86f700151bfe12b800a8dfb07fc6f546fb9faa29cc7eb41ed83da2f6237cd07904d11bde10c80c68deb160c2ab46f397ba00cc2b186f182be06e2024c0490062167a091cd910246363a0d6c0530ddd06a60d681a913d91bbe019859e8d832c2436046ed96222bfa0d9cb2303662b1a375c0ef0832073a374c0ab039d1b9e52e8594876b0ed40e745db8c1a176a114cbdd0fea1dc41148c6f0b6d020604c80808dc715645fa46e18fea074236ed01920360d9c7fc90008db7024435f46d99c26083470a42b18a6a380413b42019ad208020f6c2b1008607b236bcf370da73c3479046d19c26204470a404781ee011c07941ff9c2607fc70a46cd85c60fd418a891f0dbe0742364cdb502c236ca363c081039516e65ef8781158a06342dc46c593ea1b7c4f446c39fda4002360cb110aea1af45ee46bf82be091235cca790d71169e39185a6887f3dfc21f8f808d7b057c27e46bb96222bd20c3c3f3030e117a35cc9050b690d1e1a6834703951ade04d80be8d6b3b241838eca8d6727b40c289e28d631d941734095812a03ca105c2e70399078610581e08b433ddc7c6408181021682357c0550cc90c5e18b82f08d5b04245fa46ab88d2114a0b8c59902e2166a354cb05161e2fda353cc7b09411a96243845a8d47079c0e746a196222cac57b445788ae3144229469f9c8639622adc6cb0ab51a7633c81cc8d372c4457b46778cee042a1e4cbe905820b8c36783c884c3158c13046998dca156a34bc57b0aad1a5606480cb03951a4e2b4803f06dd1a461408c2f05051a3e08581cc83832f740dd8c2903811a36340835c8d1706640e5441d883a2fa2340c679021519fe019844a8cc32f6406486608cfb054c0c985a48ce70dc462383748ce3297c53081cc8cdf241c2da466d959e2b440e841ef97be07bc186466b96162bfa334c34101961932295c4ab0a55112e5ec82bd0895199e46388ab0b9d199601980cb032a167a331c22f045a072a330cbd9057a0214079465f85fa0bc232ec16f0b49196e5ee857302be19660db8c330371195e0fb81fb039d195604883fe8ca70c142b9836e8ca32f7415e81530371193e5f58b6f14c615da326c035033e167a325c7090ab50d4e1a98355039519265348a6b0399191e5f48a2f08bd19165f188ad0b0103ee5ec80fb182e03d2321c08d01ed19067f490028bef3fa47fe42a79fb63ebc15345f59f0a3e622f9cf5b1ee917c67ad8f6e8bdb3ccc7a445d99e123c7226dcf091e45135e26d84d689e339ac73f44d389a6395226ece3f1ca9136671f8e5a89331264717426d84da382a150cdf11c1509de6f88e0484bb09742788f3484bb085c26c8f1e842f085c12e827705423b4210bc2171e15097626e825d0bee3a5a26ec4d50bea3a0226ac4d50be639b226ac4d30be2395a269c4d30bda3902269c4990bb238c224cc27d09ba386a13ec26d04fa381a136c27504da37ca1f0c01d00362f640628498805f003c00681d300a60c9c017437b94c2075c3c3876f06f50f7e0eb8a6b10720f82119cbb50de108061008d7f046613546cb4275840209d42698d8086c30f7c1b045fb8bf60d8231fd00b203d18f6804901e8c77402c80e4639a012407231bcfe31fed18d67f18ff48c673e9415746239ef63e4a310cf7d1f21187e7bd8f908c3b3d447b4461b9e523cfa30ccf2b1e81185e14d8f14841f3a2c10746159d1a083a309ce611ced183e7318e788c1338dc725400b8016389a301c00b1c49080630182011ab5180e6ab8d6e84d341cc134429fa0e209a213dd07320ed09ce8389076818f031c7074257818e3832005c0c70016384210cc2571be9031e3018273053e09ec06382191b7d180e12b8df88bff095c6fb4269a0ea09a21afd06706bd0d8682a83608a3f414428f43dfa05a0f7a2fdd02b07bd133681484cc8917409c26642af9f6e0aba155cfb505550e5e7d9839709163f021cbc3971f9d13c678d84d9842e3c1a14dced705350a5e76a829684f33b4c13c44d79d9e09da10bc2a109ae136476682171db9136626c8eea89af135c77c420f9d3a083a137ce9b04dd098e74c826289b73a5412e42a18bee0a8426d8e9309e23a8a26dc4db1d6117de73e85f59cd217ce72985f19c7a17b671685d99c2e1376701827d84da37ba13acd95046509b626a84dd04fa09d46db8d9304d913766ef8de089ab35f4269cd571ad507b667581ec856333a40f64269856209a4269908084d309a484442b185621354269907e89ab09a484343df87be410426a903687bf0f7c82544cd899a40fc26a9034899b0f7c82442af855e122c7e242af872e3f4a155c2ab09163f0a155c3971fa10a9e153848b1f7d0a9e1cb8fcc85370a6c15382171dc90a9e26c8ef28537135c7804297852e0a6c10b8ee285371364778429789ae3bfa13cc279052e085c770429789b23bba13cc4d71df909de13b8279042e3b7a13cc4d91dd909de26b8efa841f083c13b84f11d5509de26d8eb884df0abc13784f11d5109be26d8eb684c70aac13184f11d4d098e26d8eb484bb0a9c12e84f11d49097626d8eb284af095c14d80c71b76) (q (ReplayFast.packedGroup 6 0x2cac5848afe9067066c0d640f197b211d401f80f086670ccc5f548318e121c340e6482f97ce015c2438398811f278c64a89e480e7073c227808f00d701ac0398065017d07fe6f682a117ba387470f81ff1bfe09da416c5a908dd040648281010b690c664d683188ee72f743fa87730b3520ae52381a508a902a6125806d01520aca411c923073120860fe8206903f0b8c0e8891f13d911ae2358bf48c1f183c72e8e50903b28bc4ce8a289037252457a48178c022dbc3d747df8e121c340fc473f819a16ca383c97f0cf2196c5ec463789261c1a31ac93f0fbd0abe157863684f30abc31a426384c609e212bc2571c411ad60638e228c6f1cfc31b43978e7e3fca14dc3971f0a3e7a14bc2970d6a0a6c78b47c3852e3c4a3a0c2971e210e5e1cb874085573e8c15541b58bae06d22c9cb2b0b262f7a162c2c517b110b63c6842c8beb05042fa477f92921f0a2adc13f0ab51ade01086b68bff05042ff46ed965629b4376465597d217f432a46f992161dfa35cc2bd0df106b606181ac8ccf24f435c441d920a1072325c8270d96192a326c66717c50d161a2864c8fcf01443f3466f936619ba3b7c5390edd1c9e3938be88ed720943b582e6847f024c11f4253860e094a150c4d70541190e3218bd88227026c08948159292251c0e64813972e15f2408cb730af12036414857690172fac23d855c900f11ec17846e797d626545cb86e6900b3e841554803859607340c789ec9003265c37283148fff2f6401a80f88fe707e42c2465f8cbe072a3f8c99517d51fbe5368bea8b2f2e042cb47ed895e12c40e547eb890e1172066c0cd17b11fa60898c0f0229123e24786348fcf030c0ca86ee84fb09f424c841503fe37fa3ecc5690e061e8208bc7d90a0e2fa2034c1131822045a032c06500d209223f2c70308ed1f8e7c487e18e823e741cb46918d222f82039c06f00ee0922035c06b00e60922370c7f90dc11f7e4a583770e062f9a2a0ce131c2a1b442a0418d831a07423eec021003e006422786b68f6b027c3da47d99efe10647c047d796fa165a2fac4a5121616d2153c5f5054d10964a084248fa3110c80087cb9fca3fb23e4c7150e26106a3e3ca7115e51f162328be88e531ca45ec47c396562bca2adc2cb0ab50d3e1a78be68f7f03a40e7406d848a01b412547bd8bfa0244127427597b235a413a47b9807207ec0e147b783f2251c2da46b785ba1ada227c28b089d1ed605f828d17c119fe5ec846917b2032c33f47b1964a2cbc16d47af97d6183411185d08f5b26944d481cc8f57158418083450f5300d41b746e38abe1b8a3d3c0e701d6141416e47a5972e0df23d1c2c5097302c45f143eda01a403c25c83ec8f430dcc6228370865f0c2c197479f8ac2119a060c0c10186072a3b7c537039e2b743b745198a0a14640e7479d8e7e3fc2239c09108e51e6e38a871303991e4e5f483030f251e6604880930c8d1e5e0868c1d021d1e165f187150f091e56556830e8f272fa42038c1708011e2641487888f2303740e747858f0a2f8a3c7c05707211d865ef87610f1b2f9c5ef804f0b120e7403083688f1701341dc47898ef62f82049c09317b11e1645685b28f0720a45b98b6288cf0cec233477f860e058a3bdc14f051610f23bcc04d02291dd601d86828edf000c0e8476d81ae03a42704769860a12523b3c9210b6919be534866e85032f841428c1905011d960a98763857a09123b0c05708591d7e23a86928ebb055c27b466f927619ba3adc4750e891d665f18829115a15423abcb2b0ea51d564a4894706b91d4e49f86ec8ea30b14122435980860d623a7c09f07791d361698be08e9307341858921127616d23a3ca5d065f2e5c5b141a785f2072a033c11100ce04320bfc715065d05ae0b581a702fd1a5e23483d308ad1566079806b01e908762ac8696842b384c70a8215043a073a3a2c3050ac20dba052c245014a09223a1c2ff06ed1bee08f812117e91b2607781ce8c932f743bb8b0b0b310e4e5f585e9072508ee039806b048508e611d823909ed09d613a81228bb717ac2ed4633856e1aaa198c23105090c362f783fe81631c4419840af816202bc18645ff8c9219ba247c48f0c650a9e37d848f054d0e5e247839689af1b242ff42178d6a135a0f6c6c90d6a07b410b8f2284f31ad413c44d58d9207b426a8e84852f1ad414b46178d6a185a12bc6c904ad0866364821884db07b4364826c818f1b2406344d38d9207b4269425d83da1b2435a825d1e9118260f686c909aa39fa24cc6c903da126213ec6c903da09f213ac6c903da09d2100c6c903da08022fdc00b0c11142e28585fa86c3142c1b044cd8a161332245c50b091518de37d86368c6b1bec31a42ab891e0aaa157c48f1f4e0aba3a0c6fb1fbd1cfe37d8fe08e7706e402581be89d313a45f1473797b211b40234733852239ca398cb01160e2fda396c05303951ca607c8c0901ed1c9e2d68c8d0b511c964d089a303991b9e5b786e68e470314089472197ba16dc63e84a08cb72f7401f82bd0cb51c7e5ec846d006a03ca38ec0350ce51c6e1d6803b06e91c6619f834303951c5e5f480910bfa0ff2387cbe908d20daa385c1ed0d9209f420a84990a6a3802383c70306e11c1615e80f28e070ea41d58bf48e030acc18983a28dff0244049845e8d072f6407a8c1501f119d634186750215) (ReplayFast.packedGroup 6 0xad24c1cb6b0af906f60df8c09037907fe0ff88f2930308c42c0497f94e6128c406497d8e2620522f1c46508b115c627f8c2909f107962b885e308e20b240f2497b89621fb41a3866492f300fc2b9846d0e320de24bbcb7317d525ce4b9821691b7064c46d485185a6043201bc03706e5213e42788510b5125d61cb900492e7254c27843d39e0a2f9c78c83af07a525c680282ab0f391dbe56f876e92df057c2b885f909ed06e65ee803f037125b62ba88ce92d73a1c13748b982be22e24b3c03f123925962528afa8f7f01843df495f9c3a23ca4aecaf719422bca3a1c3a70e8523de79b88f687830f0442c495b844e08ac0e5495990e2148a19ac3a70669255e1a2900e92ab091c6138248882b1054722487190e22bda4a9c41509b91cc63988afa92a33cdc47b8f5e8def1e7482786f6929f10547228e58929b113c12746f7a00a406424586f68bcf15d457d4461867211843818374857f0afc2f344c1898219b236bc6d711ed252e1bb8c0d06e925162f5815f0ae61fb427b45398ae61ab229bc5750d590d1629b8539039d014602880c306890b46168811091b708b446d49418df601a2017c035005d04de1dc8797026e1bea23ec2c308fa179a49cc6010e1615740aa82e4926f089413243658cf20d9434049358f0e1daa3aec5eb0eb924ce517893f145124c65c08b7b17ed1b960e6864b8dca192a497c831112a24aa496c8d109d2321c13847838d9a1b140a389108bc311c40f245d994da2e5c3c145c38c0a17842e143d38bb20f4a495c9050ecd24a60c68ac6924f1a1c36643bd828a0b8c36f83bc924b27d4393491d88da0dba406cbeb16e6203248cc2dd0771245e5f583cf0725243e236845486371e1c18d458b923e243a27dc8d30b15053e0a784fa922b2f8c41485b2901f10c440781d0922308d45ef81d10d0e149a487cadd157d242648f83f492072e345fb47a988da1ea2335ca5b0cd5240611285b28daf3c645f38f05075e1b5a47fc4cd0ded21b64ca886c91fb292c2c548fb85120a1a0a6c165029923e60a985a491bb057c35a4045932a248433340318062011228fcad515b62fda1c5c51f071517765f585dd0c0a170a46cc5d1113b17742f18bf48e1718045c184f68d6b18045b784f684fb236444e827c8c7f237431f45ed91b2227438543d387a617b20f6c8d9113a1ad40f644d5913a236426a461d87a618721d0c3d3074109b644e826c89a7227446c84d28c13227446c86088933227446c849884032274100441591b210522fdc8d90bf5002e46c800b1c6e39321afc8dd06bd0e2e46e838a91ef0f4c7a648f591b238d2479c8d91c65167e1e98f4e808b01142cf45bb97d616ec61f855c91e30e241dc47818f022b44442480982aa1692356c15f0bd613da092c2cf024a044a27dc1650b4904ae27d86ad09ee04ac27d469388da1a4a12ec8d907a6227478c825c8def23741b086f68b8f2f7c34388090b8d23be5858af491db2dbc0488be88c9f2fac4ce864e91d72fac5b8880c91d331341b642f3839e0acc1798374837315cc0dc48e79612298c57a48e581de02b40e748e3856619ca0a6c14d0b4923862b9836c91bf057c43948dda0c22e8483143d39e860f4c7a189991e890f4e5f483d31e891e3e3c78be691b7055432e48d99c520894715473397c2394472e873291ab2fac2f483cf0ab908961128be091232fac44885be919f13fc61684fa919b113c28848cb88da2292464c8d10db9230e3ce9004918311d43d4468b83361a2a45fc4f1042d1e7e0e7803b0f3d22f618285e909fd22ee1828376917317ac12548b182be22c245ac4a90bd60602458c2bd0499229e24380c508a9229624380c508b1228e4f38c9b13c922860e687ad0b691f164d889a7132a1f1422c489f82ae052a13ac275113b354c0668d5490df391472c886e91371d0479243938bd212a41c98c3f0b751af637d83b88303158c35e417b830205ec4f34895927a250c0e6489198c212ca447c825104e0732152c2b3054a1c0a446c15d048d22265f48a2f07e522165618c911589220e0ce819f05c9220623f846308a911ae0cd819905c91186230846a805b2f7401c802d036d03ee5ec811d01f521fe5f188290aa121f61318e6f1d0521ee0aa84f690f3014c5f3406f87fe01bc20342638d6a098a10bc6b5042d09be35a826e8c2b1ad430a420f8d6a083a12ec6b504b9171e46885c690ef14ac2b085568bcb17940f240fb97b200e407d459597d62dcc4ca859486432fac4ce832090eb2fac4d3858490e717f412248718aea29f453984f69033384c40c8e1490df0a44737418d82e206342cd45e78bce07921dac9f5030627a207fcf2d1e5e03fc1da486d96de1d1a435c5b718de166a434c8ab11662fda433c85903e1219600281d090c7022c07e486181ce03ac1b7485f82c6158442d485d8516092a42dc0a709fd1f7604587dc90b30a3c1448bf4802f005c00882e490af026c034416d97c20a2c0b6828090ab2f9c1d18c1102cd214e45488c50b0121365818b2515fd212e2c9853d15f521265f589b10b09211e30085e90b19211624380530b3e039c08846b59d220b1474740c78d6a031c4218e08818f031c71048439c2638547008c391bfd164e2c98be68d5718c41e786aa9083024415e8245107b30ec121483781ae0ffa324cbdd115a192241ac93f14b6)))) (q (q (ReplayFast.packedGroup 6 0xeac1d4862904911f965f5840d13e227d44908b97132a062239bc737034a115422c862900c624ea39bc46d172e265418c809f0d220a34227879f000600ec4b089630cc21b32166c44916921cdc0d2845508b218a403182cd0fca24ea39bcbe110ee2fac4ca8b970ea2174c18082fb0cd2126c44f8695039602142248c4711520b540ba846d12b21cdc4b7828d089e26043cf80030076143c4b089630d9a23cc0c0818a8e6f21dc5f58be1060226545cb8751060e1d9c1ae8737051a113c4c0879f0076248c34088f3124a023a4c1ca6d0af91f9630385150fc925be5cb86910e6e027c18c47378a221cdc142495982ea02145cb85890c0e14544c0851112b20b1418c8271013e08c41434959810a14444ac82b905860264381896f039d26062c4828d089e0acc027816692df013c0b349598a220a1c39bc2c504621b72224c4490a221cdc227493b8d2224e6147844f054624b6027839c8cc319840c5418995de2ba42cd818d02e22b240c486cc91f70a343cf42cd859a23ea492c7350db91e963888a470f4920462a384588f4b109440e475197d620a44084611907a1d422e9cbeb132a1e92124cbf510b20ae412442d58c220b542e9490b814e090a034c23100d123564c0810c81d703ac052429385261c0a436c82910d91b9616586e4892f067c46a42ad85ce125c0b084fc85530ab415481ce91eb0ac437e895e87830dfc1e082b2845708ac03f46a586961a92097c8151451035605b80d502cd01ae045806a80e304bc03848f3858a03ca478c92302cd1ed64f183f513ee1ed2472c8ad111e16ca2b2c0b701aa11da23ec56508f90ac6150895f056216a246dc30b0ecd22a60ae843d015a13f242bc11b10ad1df614588a88d631df4358487790ee2f620cec19f033a072c2a389a891ab06740e548778cd20d2c318858911aa0f6c441887691ab11b41a586310f1122a60ae843c8cd301543344889905222b443848798af2329c2bb41138236044a438c5b318f21602137ce6f04dd21be5398af2909701b40e74845807e11b407a47eb9e76167a378c9130d5914de4ae8af315ee29cc29b45f990e22bca01bc33d006d178615e86f084f717e42f0426984f609a23e3c93f15ed1ede38889668b7f089441485be84c7394413147af8d9e24923c5cf8905551e2606287ea8bcb1f0c792422f845e1752164c2c90bc91c8e0cc88f88ce31c54389879b0ce2242c3b3429f86821a4a139c273053d1afe19c87ea8d6f080413b46999e76170a333c03f08da03ca332c38511e118767bc8f8c8c2f128c2f587ae8c2b28bc4448c730b610f1615d889c8783026c3cb40078422001a152c859078a0f02151c2a505461c0a2ffc0cb069a2112080c93b028604022fac13d02821eda14bc615052d083e107829686bf083c30b427b86be09ea139c35f04e5167e2cf861c8be7167c7b245c38b3e3d8a12bc25711e9031e06388f484df3a2413745a99c3e23ca2adc98317d514c64968be289e3170c5f5439387262faa269cbe7034a015c1ce4463827a17d21cac1390ab50e3600f86b6870304f42ff4317844a1e220f2c4b111b5030e31381e4805f030c01742f18aea212a0dac1610369085e4d08666826f21bc5f0407780ee239209ac4d3042d034e2c986bf17c62f6409a80d3026e2f9c46542eb8a6214cc16e42d18fc217cc7c4417b8836261a09bc93f0f921c5438987c7130d04d65f58a6d0a41042637d82d117e9034e5f381090afe164460989c514da2fac52d8a7114e61afc5ec8bdd0b262f8446d80d3138a29b45398bdd14b62fac5f186bf02122f645f38c13026a164c538838d0aea1ab2069c2bd12de1ab40af85eb044615d42e8824b048a0e34175860504aa097c42c8093010a118c23f8347026e19944b386991336072c22c82f1062e034c1c0817b13ee127a09ac827018a04d21c6c89515ed04d609c89c0821304245ee89c514e6296c5368beb0bd61ab4083815f12de2f6415e8bdf17ce1afc2c98959069e24fc5f08223117217441478289026a2fd423188a717ce316c45241378df61c8a099c11d0f1504264e28a6d17d6296c5388a730d7e2f742c98109112a2bdc2ba86ac82570b6c4438ad903c504264e28a6d17d62f9c5ec88cb17ba2f645f186bf17ce27145398a5b14da0754413864b0272156c04f8be10256121c3658593145e24fc5148a3f148a2bdc4ee8575161a2c0c084890104ca22a41188bf70f2e2dec02984f10e4d04265f581e5018a177446a85a90c0224e443c8571021204da095c487018a2fac099862718b609941188797071a01a40298395023e048417881cb045a055409581070df6227430283288cef1a1433b49c9810a17524e2c5930a421afa4e0c55b0c96027c5f0848710a1115e1e7846908ad147e28f900e937b2fac111899b131526ee2f5855c86230c4417849b5858a16ca4d4c09d0219120e0448482934b06540c981ca8c13182410b48cb867211b4465899f98b6229a4abc9572019266e1ed899a89f72e7427d499b85ca1fb446d46bf97ba1afc5ec486f9ca221ba1e0c3c1089d263e7b58f7289ab0d74436426389aa098a4c6c0670565262e2f587ed0ab9259e52389328d7f145c2b98966871f17ac35f438d871a0e3c0864987912a24ac0e649858fda1ab2278cbeb0bd216ec4c284f6877b05241de44d389a60a44278498582aa) (ReplayFast.packedGroup 6 0x4321e5c2251052255213dcbeb134e129a0fdcbeb172e21d20fac5e117b906ae5ee82bd0de506760fd804f03dd05ee1e78848817f28c43eb405b8cf61c82024c68b0ad2155a001c34b0005011630683288007130c5f58003132a06ca001cbd90006130c24380570b1203145f58995017e2f82001cbd90092130c5f5800300b629cc62f8be102f6130c5f58b97008905ee34984e1123a11b41d683a70bae181c4ca8b97033a1612022c4c317d6016c53984b5009216244ca857d16d62d944ca883b10722c4402288950c9a2bfc3468b231652016425d8bf705b6290c1fa831503ea23c202dc4c317d62e5c2618be102f6000c349846d0ac213841d38607123a175c02d8049033a130c5f58995094d06761128beb132a1934536855b0afa18045b2877d00d607c416282710b3216dc46b8ae9160a1aa416d8a43081a06ac1ae8735021505ee2618beb172e1584024819d09862fac41d8839132a1624326800314da05ec44a8b110ab615f433c8aff02162d9435a88dd16462ca402c81610b3a0b6c25d8bf707ea290c47881ab03eb26242d3419d89862fac4ca84a683131df403540998abe18a4161827a8093130c5f580030b12033404c8a730956317c5f0818900ae121c1698067021a06744ca85d3172e02742be852b0c02012433381cf02ba07d427a437f82be1d8a151c15d048506260c4809917b21c44066854f121d062604c8a7309862f64384870d18be2fac00181a5132a030441c889706ba06241bf83cb09c106262618beb132a29cc4908b970afa10344df85b513e208945f086010efa1b1462f8003042e1a4c27083a7130207c40c4409997b21624261809917d6033402b8be1132a121c05fcbeb172e0b4c2538a6d044a15f43ca86010ef902662618beb00061c343848bd9017e203c112883906ba2f84392830b02f601fc0008beb0b121584236866909c2155c0e5840d074e18a43178085172e27dc30385110afa21843008099054505ee41c872502f5203e384870d0986030205fcbd90e121c342618beb0006203c2b0846d09c2016c1d380bf044a20e41ae8be10e4a00042278497010a144443085d306162e5c206857d13ee180404c8494817f1c2438684c30181026604c80be901f130c5f5880f0e1a20e4392870902f5203e384870d098603065f5830b0181130e2618bd885470acc151888c8fcb18c435247958222199c16e478f82ae10f2165c2cb02f5130e26184a90b1218c42ab8560898718c426145bf97c218ac30585be8ea3216c27b46e382ba13dc27c85330dc5199e333878e83eb02ac05081f48e6f29dc1734707873a199e05c83988cc3248c1cc461197d62e5c2be41ab8d8a27a40d589f313de203c16d459b97b20af4333450d8742187a23ec62508f90a0e5f082230c0a0a3c14144cb88da0b943c444c388da220c3c442a3874e0eb4151449381321a421dbc44f076e2162229c1970cae07d2224c83303950f2e384892e86431a54229431f891a2162154c8ad0eee166a151c2a905450c3e305848d04350ac613a82b085ab0b1430842cd8ff21672163c923105d0a1e171890903a109ae381849306ed000e1a5800283c32fac414832083b7205433541b397d620a40d7cb7310f101ae227806b039d05d612d826b049503065cb84b480ff087c44f40638396126c44f400380062f62028c205039d000e5f0887717d626542c48b970ea20c0462382fb000629cc25684cb0986133c25a82250efa10f4146844f0566078439b400390ee2f8417d830117d62654330889f00a221dc5f082fb188e0c045f58995172e1d4423686690936227c34a81cb03aa02140018711148e193422488390f4a181c28882c504e208c446b806305aa05d45f58995172e1d44042851112de0b144ac82710efa08c430082c70afa027c3ca406394da291c2e98beb172e26542c4857d0c022dac454830f00fe0a1c222843702ee155c0d781db1045000e43b8beb132a2e5c0608be110ee2fac4ca8b970ea20c0417d86690936227c34a81cb010a0b3400184490c9a11b42c48b6b169206cc0d2845508b218a43178063127214320d9c87717c2174c6238beb132a2e5c3a882fb0cd2126c30088a90602227c34a81cb010a0b34001844916922d945b588390c9a075423683070b120c3c286828d089e26043cf803b124623cc1fa827113de26e458888d717ee261c4a181b30e0d0306536857c80a3015c16980510182072c04e83cb023a0b74227831e8e6f1624112843d089e013c39b8085048a0b0c112877d051a0acc147839d08fe121412447378cd2072a330c225094d181e14588fa8a1b144416282710462235c1438177035e143228ac6d11032207a0d7c3f515822af40d782da8a1b248c417430f813e026418782b3039e013c478400397d626545cb8751010a07542e98c4706020c1c386830b0afa12d4300889706ba22a43b38921081a27d44f8850d08da0a34227879f000600ec4b089630cc20b8a286c95503e22bbc5748928859b21dc5f58995172e260c5f082d502ea21dc5f58995172e1d4433482fb0936227c0e580850d2a11b418085890c020b345f0887717d626545cb87510ba60bec334849b05aa0c0462388a9113e072c0ea869508da0c1c2c4870d061612d444b835d0ece1cdc2e982d5010a11b42c486070a2a14340c084fd02c21f940d283a308aa)) (q (ReplayFast.packedGroup 6 0x1fd416f4093812611ca519ca6d0a4528b65cb899516c5288e5f4899107e5286672e8e7291d32c244744a1396162bea508cb0b15f5283e1a7833b12b9273e2c9858915f523a642d857511d126864d08bea925b23e40a9817483b72cac0ed48fb82c2054c2cc48e991d2283a380c2b711f519f630080a8862305bc33e42f585ea0c42212c1cd084a273a2c8cbe70566163c49687008437164410d4855874e2152507c57510b60dba506cbe71e3203fc30d4a0b97d620e40fd4a0997d620ec13d4a07927e2c2430448fd973a235c59488fc939327245f548218b2620823c0cb2b0f0121760ae885c8107020c0e140e981d20caa49dcbe7067224ea0dccbdd02be06e2502cb2b15e5280e5958bde940318042f5887893b32c444ec49fd83fa0e724c0c30506ee1f2c4c049f98aea158457d49eb88ea00fc32949e58ac216242ab49e1861626824efc2f7062126664ca899910590c6e4128a71063526e65f58a6d1025042e4a4810a834307ac0d082068e8b1d142b08035011a26e24eeca6d044608940fd485585fe0dd2328c65117b90c4e010802317ce0cec15983130b0621524edcbdf0d0e1fe416f4697932a1a5c5f447618ec22f9a495ca6f1255276649f860893af2f8c304871113ab251c4a4895493a7088c21e49d193a2252430449d188362bea2acca6d16562bea292c5590a4a19ca175c2eb0df5272653189c8939f1eb43b149cd861607ea43dc87b039500c61aa803093932dc42bb49c5868201224e1c4bf05c907de0fb815b038516ae17e84808b1b18042d5858c89470c0c0f383fc808b2fac2f484a3008903ce2d6809301e51c0638081ce93832e5c4f149bb818a1a0a4dcc52b0ed126a6021867293432e5c4098c890b09265e318898b8696243a070c22510521b6a06cc0d901c20ffa4c4cba106662f82378c3070de1261e0fc86ba9307000c5ee490f879e147a36dc2bd0db506f65ee815b03ee06f22f6cbeb06b6129a13ec5ed04fa2f72416c9bb17d51a3e416830706dd19c61488be089970734344868e881f04ec487425784ae384c06382191bda37ac61b8e148613270c18383fd0612103a0ddc1bb17c509ae19d826a89270054249420b8276082a1e0c33909950e0e1c183c08bb7264433844998446176a09bc499026d259e4c58bea91b7050446d48899322259a39bc8390e6d1d8e52f87628e8f22b43a3484591122f8a23cc84517b10b2623c82c88f5f1ebc5f444fb966213ea495c993125517664ca85d88aef2fac2c68c9d0aed220e4418be2901f2d845f5422f87ae08ba357c34f101d01fe256807e8cc30694330434d869a1aba438c87117c520ce11089c886a30d4441946178c2e2faa325c9970c95040609e81008beb26cc2fa4117822e3dfa3fec7fd0b4d204e4098bea8ca300fc328427f846209fa004ca49165200224c0c5750c1125c632b81bc8dd318045b888ed0ec9185630a8be8837f13f437481be90a7214c5f1439f82be0e7a475ca6311d50e7e2b9839e92df0d7419746598cb22f72155c2ab1f123e2c2838f570be1258e37082de91f723ec5f4496194ba204a472c8e517c525660d481d092ab23945f1492992522fa249dc2b306550e8e0628bd886572f9c1958c13074524e617883a290f321e45f5492f972e27b2494c5ef04462fa404883ff0806029406b806a919323245f1492597b2011c0c446698bfa0bf4334490f8f0e082c5408ac48a8f121c2a348ffa02a413447f49098696218246fc4a904c120f60e6889510621a02351c15f0bfa20f446f41179f02045c351473b832e2f72374c73b0dd1241e5f483050ca923ee17c83fe8e1f2f9c1a588fa80ef1c3c023807691f7162441748f5890e015c033407780ee090a41bc8370805234e08d864291772fa4234808707fd1e862b487a08f6f26443db489f844621641254811890e2042441c271190e099243bcbdd057a057c0fa8c33036d18263048af690eb30cc0f5486188d22292248c225105212445f0485b96162f7401f4851819a112a411ca6311dd169e2d381fe900f201c0e5422f810e08ba407c92307311f2e2b088ba872f41341cb85d30f9618fa3fec95f0a6a07fa3ebc9f914022fda2f0ca5b0bc11d8e4838766881f103c5fa4753965629b43a942e190720b823a4cbd90076047407a4747858a180c122472585fe0de2390c2d310ad1c1601d844e8de7000c5f343c783960f0e17e84f6854b0a2c14682a507860f1c0e743b18762216236cc0910eca112224ac9a70e9111261a4844888a705a4229438d80de125214ecb710db10a561c68295053a2fd236cc9a70e8d06765ef81970b12067235ac0cd0e0a2f62354c8c511a60b6a105c78704151a4e15e844f00d6056421e466982be1202022c04517d503c616288ad01e22f72333cbe70b2607f41cc8c4d073518266528af48bc32cac57d45b794e62cac57945a789ae2f7c7008e0911e908163fe820517bd15f616282250b65114606684508a8f072c2a3805300cd06ee5ee8871058a2f6401f81ba826f09d426b8e0912be04da2afc6310969147e2348788830b2c2c57a418383060614393449397c2126c22784928987394430444bb8a3e40321bfc09d10a106f60de8bdc84b302141bf410f813e043a031c52b00c509467c48970842b2f9c1cd8c53065501467098e15042a2f7429a8bdf0db20142086c25904a2) (q (ReplayFast.packedGroup 6 0x269c5f0810101d62f9c00a8b971656005c0b1844903ae04520b1c563061612a400081cd06ba082c3c3840f065e04ec0b08ac50b56120427e8be905ee1dbc5b98019089e274a00bc563095218c437a868b002e126208ac79b102a1d9a080cbe7119603ac5cb80cd0e261c5418581a902c6094c18f8921063219bc080809f17d217a45f38bdf00ae0c1c2548487022a1e5c090811f023a046c16c86e30e1e073a18fcbe701d6094c5ef8631002a1e6c0eb833c84a72e5c4d3816303521c4c38a830b060e03ac254831f04a61c4c38a830b01d600545cb8413028620e4105813b02c218c45f389a7071229045f4441381d618c400a8be704a61c4c38a830b0f3624840808a4117d10c7e49789210f360d74105813b02c22a4427b85630eae2f72081c92317ce23c41cc8103063d0e2637c89bf12dd094e3898715061603ac5f3863103ae1e6c490810113162fa211ec2230ef9058e50d81a503521c4c38a830b01d612a45f38631002a25a40b18001047a1bcc5ef416381d612a45f3833b0e261c5418589a7060e2e5c066879b06ba0cbc09d8a8d02c6217c0b082e117be2f8402b858905a61e5211ec33b092e27920d4c7130e2a0c2c4d3830701d612a45f38631002a2e5c0668561067613841d683a703520694246832f0276116c546816310be05840e782dd047a000449089e7013e04540298389039601e42ab423d8f360b8426a41a997ce0c1c075833b0ac213841d383ad095218c44d387150e2600545cb80cd0352116c112882917c217ac22781890efa274c11e87a7120e11b40ab85bd0ffe104a0d4cb97134e06a4389871506160c1c254892f062a24841ae832f02762a34129885f1236073c11981d9048113565ef872117c11236112882906ba2f8400085eb089e06243be89d30f4e055c39683b888b71584185830709520cbc09d89bf151a2fa423a8be910be22f43a286eb07f90e3645988ab05b61f5c5f48469079e180c1b54353833211ac22d426184c2260a19ec35309522904130898317d1061604885ef030903ae0758be684372fa418283cf0719068616c848d04350616113876481d703ac53684d5067a29b407581a1030a2f7457188cb0bb621445f444d595ea25f4465433d94da03ac0c2895b002a0cf4075897d11950cf657a88cb0f36000449085f500ae2f742ba85eb060e0d344bd887a830b0cf40758a6d030a25f4465433d81d629b419e857515ea25f4465433d81d6256c2ea8a6d019a1354112882910762f842f587210efa0f0c075801511960acc3cd89210bea0c1c19e84e089ab29b45cb813b002a13542e085c909620c9c48344d581d6005426a88cb064e1e6c49085f5060e1d7226ac0eb0baa256c46580cd0e261c5440a879b13b2236c18384e10ea20acc3908be08787225435d42e789621d720d0caf312fa232a09dc601108e28b45f440eb92b6015c5368015027604fc0eb88391546164c59580eb15ea15d40d081d7002a0b9c2e285cd068e241a173c1d7002a0c9c06680150baa256c09d80eb14da2bd42ba85d90286135441c8a2d0c02232c5b2899515462c8c594859300ae2e5c50f8487058e278c497882f013e27bc3f488d510d20b745ee897b115106865f485250bd20b9c14e81a103ae0d1a0d0c3c303ae1f9c0d043c397ba261c26f8aa1182e02343f6876885cf2fa40eb85e9068e29b457a857503ae04fc09d82e711ce194a173cbe90122137c5ee86db0fce2a942e585cd0cbd06860e587ed078605841738be102ee0b4c0d044df97d2261c26f8aa105692a963f381cb01662612075ca271195039616e80e501d52a8e5368af3144e232a550c3051181194e0a1813b09aa2c2c42d8be917ba11d4329495b94da2f7c5028a27119517565f387111195023e163808e802b0054006895b010a2f841ed85d486ff015c1bf4a9f802a00344ad8258953b0d3c4308be695372fa423a830507fd137e5f4847509bd0f1e582851a837b2f742f481bd032a1fb41e34a999152073a19ec33d064e1fb43ae4a97815a10f2545ca85037d103e0a18839081e2d8a543c8cb17cd2a1606e84f6932703d40ad8658880b264c202429f860e244c14f48db82860d6c46d4a81808600fc2cc4a7f82ba113c3de49bb93762f62020c04100be0ee253ec9b117d5241e23687888d7f2fa423a8906874717342e283a317b211b435f48ed8c022dc4476824294e3000c5ef4a6b97b202142cd4945802a0bec4a24a6982c213e2533c05706d123e625f88f890eb0334132420790ea081a527c563149d299618081ce93fb0bc44fe4119823a013408c43b387660ec2530c09114bf047401c80fc88bf0c1c22f482f905e02e41ce4a5988da0ce445348638236218a387cbe70e1e0d2c243805701720e4252bc03f0ad211b41a0850494ab2f7c6ff85351471294e399896a8ec724f43b14a5189ce13bc48e44b3896631941944a4f89521bc2526c019004201ca524c05907391bce5958afe85bf1fd437982de91432484450432188d20c8230cc6191e323c92520c347121d09de13a82768e171c2c2d84525879e1492385c3070e1528f6313862d17e928ee02b84870f2d179e59585e688b70d4c22d4a399c12257a51bca7316562bfa51ac81508362812058c0b117c5207e52e81fa87e717f43be40f387e611bc0794525868e218207ac0f50a0a1492239cba1103e) (ReplayFast.packedGroup 6 0x43c5f18be700622f7c001854f0aaa15245888c5500ee20e441d889517c20354081819d01d2013c0f78061073a10cc21083fe81d3043c62a855517c600c403b882917c206740818b110a92153c29f883b1072225406a822517be08345f18be700062fa462a82c50c0602945ec807308d217541fe8433017603a2106cbe30b9e03345f08829107208945f3800317d22c44387844f0796091c0b0859917b219e4021846906ba0d6c34183fd0ec601d454c419d97c62f9c5ef800317d202445ec4103821e2f8c0188be717be000c2fe8be881ab2f8c5f08839044a2f9c5ef800317d20c1c09e835d03a619e408185fd06ba19e45f0822517ce2f7c0018be90e8e03540b0819d009e167410681ee81ab2f844148225058a180c44b80a50d1a0354039410397c6173c2e2879b056e24245ec40d580b2035203bc10f17c62f9c0188bdf00062fa45cb8a6d0c6221240fd8bd9121100c65cb810f17c614fc2a785550a9229b43188b2b0dda24f44a1835d0bda157c424858d03ae0c8c170878702060ab45f4816109ee0bf403b8be7046223445f08487019e072c2a3834900620d14287888480ef21d419b8bd9058a180c23480768b972f9c5ef88f50ec1171647d814a8a3711a432a440f86b6204a1c6c95f0dfa0802087cbe7090e0e345cb810f17d229b45888af512860d3c20f840f17b211a422c817b06ba2f8a1c6cbd901890b565f486550bfa0bf416a81570d29043e5888a6d15ea250c20f8be306ba2bec28d855917be2e5c25a858d0b8a2f84536894317c60d745948b97096a04042d98bd9071a0b1413282310bb226541a78be71622172c0fe810f17ce1c1c243410f8312121c1ce86af00be0fd408789e68bab2fa45ec860308d220da2e5c5930b122bea1ddc5fd10810b6616c8a34876f2fa45c185ac85530aa45ee43b187620eec22743b187620eda2e3c2e31145127626c873286932f9c1a4849d0395078e0f189ff13f607421f8cbf510b20fc219ac3010669170e27e8c4709f1170645e87510d9116f65f08e510522396413742018402257c2d488430d6d16e61c48e090b5229546f686b6882717ec209426d871209b22d8cf3d0b8516ae79e85f28b3f3cf42cf45a79e7617ca2c1c7c30c31155e3e18f268a3b1d0430c44df8e823c9a12bc2571c8d137612b8e48818f031c72344d9818e392213ec27d09b1135e13e84dc854309f4722427584ea0a8218cc27509ad080610082a08293052418c44cb93c22faa251c9cd17d5124e2518be884c720c4265420b8032124a09bc13704c5050e0a1820a81d72cac07544d5927e2a72259ca6717bd126619c8906891b066447c448392c22faa240c01f1499116e40f8bea87bf234c5ec431394c62842129c8eb17d508261298be2819f033c104413d827a236a188c4b317d5083e008894481a3087c188403181a200c20ffc93d1255002e6b4831304ea002c5f5833d1e0a083c2d381ff11a222b432284b904e2209c41280cd0e1a0f7c1a086ab05962fa21efcb11112a1822107ce7b04ea135c063820e862739ec13a84d7018e0c4c3fe820e86331b843b887cc841f0c6422d400b9cf6120413a84d7018e2114005820f12d60f7c3fe8d69062512066f68219018e39ec13a81ff0632083c4b583de8827183c209445b841e0f7c4b5441394a6083a207cb11127e2bd21efce490e650efe5f08e510522184a1dac51902be070a1c4c20109ad0d7e5f48353856e1afa19ece7b06be002c063827509ad0cbe5f08e510522286218fc30109c1002e7288be100160a4430943198016392430743139af6048c13642f797d20f3c35f42df8c0217ac40742d994da1dfa0f9c60b10b1064e001873a808301040e7416f832605bc0f94253915a2452104c3d1090506ee4358bdc8353121c1bf416398be2a842954101802a2f62075c1fd0b262f7c0f58c331041005e0f28346802b2f9c0758631002a033425481010e1a1c4463c845706962fa4440826117be005c414835d17c2000404c81630bd612a40af813b057a161c2bd889e82c72f744ed81a8802f03ac31884a917ce0404388834b019a115c5f4826117be1a5c384870d061631e400a8b97002e164c2c18163081a27c44fa80010b26160c48885b917ba0a1c2b1868b0b8e06ea0b1c5b910620c743978926802f0404075863109522f9c388834b019a115c5f4826117be2f8434b87090e1a00545cb801701d618c42548be702021c441a580cd08ae2fa41308bdf0d2e1c24386830b18f22e5c4ed81a910621ac4366872f0411005e5ee85631656005c09d855706a6058c0d286c4835331e45cb840d05c60b7c395872f063104ee2b1868b0aad0406075863117ce0d2c254810117be09844878be882071e1c1ef4101972e03ac3188be702020d2c081813b134e287c50b890f17d227d41da85b082772f9c465410382062f9c465410382021c4c38a830b05ee050c41c820b02c22e5c38a8713061604ec4d3832f01d62f9c16c858303522f745f081010952158418983bf165604544e9878708fa113c156804d0a3a040c1298ac885ef1c54389830b134e045216cc0eb0ac206a45ee87150e260c2c4d38be1020203ac5cb82d90286045216cc30b095207341ae820b0f0e0c8c1ef813b02c2274c27e828d0ede2cac442425395060efc27e89d3051a1dba08ac713022906a638a87130616))))) (q (q (q (ReplayFast.packedGroup 6 0x5c46f580af09ae390c45f8e5907a621f478686d71e4216ac0bf8f611ef23e34402879d0c7e3fb43f08f891ed63dca0bfc621091d05c65ec82bd007e15cc07a41679bfe16e201dc03b0aea226444b86dd135a1f7c4148e3b0632031c19785fb077e39ec4b582971e0a14745ec816508da00b40668e5117c208948108b97002a2f9c490805f1e320ebc19c860111361fac0b3860106720ebc5ec8f95052238ec283837d1fca040c0c482bd1bd602bc7218e5910fa1b5c2d38621091e05c47aa89c707e905c614880af1c86396443e86d70a0e3e547af8f791f1a20141cb87e11f123dac7b9416797d2112c3a18bdd089e113421e803502ae0d4a03bc5b11e323c8201dc899112e1b744d687df17b200b44148be1044a2bd41a78be700760af402f86010ae6018201dc7df1132225c36e89ad17b200ec02f40618206062202fc015102500ee3ef8be710522f8444b8af5069e2f6423680cd044a180401d8b450c021f7c4148be117ba226444b86dd15ea063c1a789ad17b211b401680cd044a017c0218a8106c612840c581f1089e0fd40f38061038a2dac17189ef11fa10c2030cbe901220ff202fc60117ce2f64236868300be0e9c227843d02ba0b7202fc46d0ce500ee3be8077020607c4540868305b900b60668bd900762f640168be6807700ec236868300be145c339402d907620e444a8897113203344148be1044a05ac36e87df083e04a435d85210aea2f742c9803902be1b6c0db802d17d2018410b892302ce31441cd416b890e04ca0b2c0cd17c21c440b5816517cd05ae5f3816b17be20e441d88150e2a07e45ec871102fe03345f080570e4205c40b58bdf17b2196c41c883b102a1c540fc86bb15ea15d45ec8339020505c65f08bdf05a62bcc2c98829044a113c0e78b9702d207ac05182df087905ae41c883b05b105965ec8133023a108c341803a82530af435d8bdc81e715840794103874e0c7a079c3a706020dca06ac23104e103462b1815f119e13d45398601102502be13a895f0b52210c13b40718cae01c40e74089840e2f7a03dc33917cd012e236804b067203541b7830517d201ec11282230dcd01ee03d800f08da012c19c80d506de0c145f482fb09a213cc5288077015e10f4068886d0ba21814305810301120f744c88810811311b419c836f060a2fa452884f3087a2e0c183877714b62c2c5498acf0112280c5f4833914a210f45c180cb075211b45858777115a284c54980990c6e0ae412780f3011627d4159818d0422066c35c410388da0ce403b8bdd057a030c12781b701c6022c108851881a321b45f5408997d22e0c52d8877069a2c2c3bb88ad152605c4568866d05c61b3c1db407b88da012c19c80d506de0c145f482fb09a213cc271830714a201dc057849b087a2e0c03d843d010a093c16182b90bb22fac07185d080f7072c04482c5115a093c5ee8651036e022c03d85190422174c06180e30ba20cc40808882811310f41d683a714b6075c04482bd01a2093c5ef808b0566059439181910422281408180c301c603a42e8410397d6094c0b5887e8113296c5ee8b0b0eee0aa40b88a9301121302074c10110fd038e302860b0e05035606a85eb0bfa174c5f440d58bae00fc324885b08da012c19c8077015e00d41d683a701aa05840ae81570b320d7c162806b044a088c37340d58bae00fc324846d00960ce403b803513a610f410f85d306bd02be27083710e3a13bc27982fb007e175c24d8649087901de145828d056613841b883010e09012e23684c909ce13b4275856f0ad6296c03b80af087a0a3c144804b01aa174430581f3054a2f9c19c871b08c211fc071844f048a039c07440e38ade0a94144828f0ad611b419c871b08c211fc22780e301d3127c05d893881ab012c17b85610ae62f7452d8b6f17ce23bc516883910762054465404b80ee13b4273857317ba02bc21e828d0efa296c585846d17d62f9c19c82b30ce6174c5f486bf0e8e012c5478a80815f296c11282231876087c1108beb0e322f9c05782c511da15da057cbeb0e7e121c3e284a680ef139c0578077104e158452d857317ba20945f388ef102a232a057cbeb04a626c44ca8a9b01222fa203bc57317ba22b452d8076811308140b2819080ef15cc5ee85610b6623bc5138a8680e700ec339404b9362204a018c10f17c62f9c0188bdf00062fa403b8231036217f4087803100ee08c4025853f0a9e15542a48c550c5218bc06a80e900e6043c318803100ee2f8c06a8be717be000c5f48b9714da3154301889317b221240fd846908b20b545f04073841a08c45f18be717be000c5f48c7910e210a45f0883b112a01cc5f38bdf00062fa40488bd880e7022462b83cd07a2018c1128bdf17ce074c02a835d0e0e07a41ce813d081a01cc09480af061102265f18871107610a444a822517ce2f7c0018be90206022412380550e0e113a044cbe310e220ec2148895044a2f9c5ef800317d2040c32e8247051a10b41458059011108362e580c517b106c65f38be30aaa31544148845115a1cfc0cec4870b95040e5888161036216645ec867908d20d7420e813c81d308c45f384b281132fa45f18871085220ec44a883d000204f44d68921070210340e58307119e0224375840081ab2f9c243404b97be2f9c2aa8c55009e1e341b4843908420174025868280ef) (ReplayFast.packedGroup 6 0x2f9c4528338855335ec6f582011ad20aa2145cbe7119502160ad85eb057a0214145824e834f2f741a681cb0fda00fc2b982fb12f20ea41d582b302b61d441e28658832322bc58685968297088c2f5894c81d70c0c1d640db86121e4a04ac1e5072e072a020c0db17ce0c341c081a717c20d3c06c8381034e2f840208b0b17ce036c16a830d0bb20b62020c2d50082052c06d8be7061a17641a78381034e2f8404a836b01b20b6204acbe701b60c341c081a717c20d3c06c8be705aa052c06d830d0702069c5f08a5b05ea17641a7803f08da0d3419881e500e60e5c3398a510ae6116433181cb074e0dbc1c383850102073c32b84e309e613440b481910ba209540f54041834e052c06d8be705aa0c3401f846d17060d3c5f08381018a0b4c46580411476264450a8a27128e252404f888f072a20544b289b506f623a4075809508bd0c3649f830c84db09b44af430d8702232a16ac1a717d22f9c16a836885eb2cac57d42f3915a21c216ac38101b62fa41e784d481b703140a58a5b11de2f9c16a85d917c2069c1c080db05b10106169848700ae010216cc339007e11b419880c30ae60dbc19c803f08da0dc41a6839714a20e34268866305760c3206dca5b16122bd206cc1e5072e1a52064c0c9069a2fa41e7846903ca17a43f68695068e0bd417e80d900de0ffc32b80da85ab2f9c0d38be906d2052c52d8b0915e90a764cf88a4834f052c5ee8b0b14b6069c304881b144e251c4aa41a797ce0e04465414b829618c41c0414b829612a41c0414b82960f2c5f3414b97ba052c0018be682970e045f48be1040a024414e8469079e17a41ff82fd09e6052c16c8be682df0e9c39240fd8e22033442b40eb807e0e0423a80eb0236023407882d501f903ae01f847510aa08bc52d837300ae0b4c32b816f034e072c474871b05e62bec0b480ea834f08bc0d341158e2a1eb408a43cb863e0e021dfc3390bc50d261a48bea834318b430581a0840b2fac1e782048593159c164429385260aca1bec6d110320df21dbc7030ce50eb626784c512e10e6e5878608867f0cfc1cbc03f0ae60bec48e438d97ba2f64236803f00f6264a0e0c023004203fa06dc0db03810e065f5882913910df6432805086e7065401740bf915e2c1c05f436b9616275a1b4c03f08ea0c144f58c4d11c10d7e5178a2286b70d2c28f435397d62e5c2ca4349933622421a2ce0907190d0e4148bea848f39441238be080e70ce41d6807286630d344cd429d90520a72191c453039d0c7e1a5863111bd071e0e38902861b038c194403d97d217a42b9830508ca0a3c07a83390ea20acc2e0803d06f10c26077857085c323dc2d542d98d2a115a00bc1a9002d06765f3834b03390b5606685b2855b2c242528af48083164c0758707073a05a4020407580ea0daa154c2390542396207ac3050bd201ba043cbe908ea021c07a42a58bca094a03bcf0d00ed091e20a8246852f21145f540778aae01da147cbe9060a17a420340f597d20c142f483fe81430ce45f340838fda13fa033cbdd03961a2c0d5402b8ac215d457a402982b2020a012c02b01e600a4012828f01410106033804081432f8411185eb0ac212a45ec80f50d0611f4145815d09fa14b417580a10c160a02147cbd908d90a265f08e51052225ca0cfc631122d03a60748be280571554079819f00562f644878be6833f2f840cf8bdf17c60a244688be903362f740e980f317ce00a4013802b17b215343ab81ff0f92255424383b90e0e17ac111877d05b90a265f18be90f6e2f8c0cd8bdd17b22fa40cf8bdf03a603cc5f38029004e00ac2a6875703fe1f244aa8487126e09c40b58707058a09d62f5818884a71a641d7424b9cf62f8472882479cb208e6148887c845326441e441f383e62f8207acbd90d061eac16e40f383a603d4079822880b72f7458d87730dc2016c0e840f383a600ac01280270052067c5ef80f504722f9c24380f317c62fac1ae8829107208945f58be109720ee453a8bd905ba1df4300840e8473066c5ee819f17be1d4c5f540f597c6066c5ee8029004a00ac0e982c5115a09ec11c8be917d62f841ae8839107608945f580f5172e2faa07ac0f517d6241424a40f58ac226cc5ec8a7905be11b442e80f484732f64301846911e507ee53981fa84532f8c25187130b65086e4ed8286842f2f8c388853084230244186420d8042007c00c82c5115a01ac5ec42079e1a137a102c5e90b7507ce5ec81231ad235ec73d8bdd0a6a37ac09a8e5083d3146c5f441c597ba22b411441b197d217a4232821a8297003c331814a831b3c3c26d418b969e21c20bfc5630d5902b6056890a82e30ebc5f340ff81fe2f9a0b2c0c90c65045e0e782b300e501f60578a551bd901ce236807280bf0c141a188c0809714d435b895280773dfc08b83e905162232016c2df04b1005600a86010bfa17ac5f489951371005641d8839002a22544738bd9005a03344148be1044a00ec15e803f14d6166c2b9815f0312092c180823909ea29cc07686bb12f201f40fa403b907620e444a8bdd14da1aea00ac8291c760c64063832f0bf60efc73d896b052e2f6401681651f2a03347288be1044a3c1428e803b1af6048c5368015209a2f9c78c83af0672121c44d87eb0f8a017c3008be706723c645ec846d1e0a35a41488e3b2042012c3be8fe5022e)) (q (ReplayFast.packedGroup 6 0x252420d435b85e60c7c04183671ff21b0a11ac4bd18e208d21a4c9f313de1ec439841ed9eae2542047c50711123c1403b8f190b421b4c13c8951011d04de80a832c811f3dcc31c878b011d004e09b84c31e1e07b2006c00d00250d160b3838906890cc680d83608107406c041432da0361332184d01906110c7e80c808286333fbc800430d9fda190217ad02106190b66810836a85530e841b742998fd6187a147c59f0c410a2e47b8f60850b0b142d940c181822faa084c1090c0d021e39380868037008c00d427f82121e7a0d3c1a717d506ce0d98bea822b04545f5427d972e2622139c8a917b106a60d48be280832c3c02041438042050a043c68f0b5901f6043807c84b72fac12d858484db2fac531858484bb2fac5cb8a5d16de2654407425b994615e2125c5df0c0a0c420f1c5a303c5082652d82f48407263c1b941eb94e22f9a0f0c25b0b4902a60af85eb00da02a429c41dd937e16d20dec2b708ca11720d9c83b135e16120d4c8390b65069e31884a90b7506862b684f709fa037429681ce81830d740604195856e0efa0b5c15709e9056e71d8deb04fa21f4338412b85ce0c9a090c2250446129a054c12114c9025e054809703d504860ae85090b8504564ca881282232f8c3aa84e48213158419d8301074e0dda082c0590a4d017602e81b681eb106c29140eb82ae0b9206dc42b06d903665818b250f8d028e80c80a281932c2c57d407d863201f2057c03f0fb102ae26e873281470e1c47f40a197d6269c53689a0812b0d7c134408f91864084139408596161782041d021091501be782825c808328c445b8596802f0a2c0378041002e01bc5f38003063e2f72020cbeb14da078200bc06f0516005c3db871108da2f840208573007e0cfc08285d900f6079406180d90a0a19cc5f383ab069a0cc41d481cb0cc6020408b8169011e2f84037828b002e1edc020857308da00fc082807b0a0a2f9c198833f069a198c06c81e50396020408b816903ba23f43888991010a275c4418083161e2c14463827f05b61d3a047c38d0576220c071823106920a1414c8a3c810b0b6400b404180de0a2c00b864b148e1c444c88bdd11fa01044128815025e0e6c3048b05110628ac52387111322231c0e382db010a1b342028675111d0216498812b17ed020e32587111322291c412812f102a2e8436282870cea223c20d8405136e0592020c01705b22f7200bcbe7002e03143908be0802f0a2c037899103662f84020828b01062f9c0f280c5002e06840d4834d012a27640d3408397ce2f847b582d317ba0a2c4ec83af001601bc2ec8057115a048c283899100823f9419c80c50342121c039846d035204444ab811f02420e5c304808f0aea287c78c89010c36020c4bf832d0c1a0eac46c40839ff2020c7aa83a10c3e39ec6bd8deb04020e2424e8bdd13b23c14810896b010a394415440858dae01dc042408f80de2f745f38be1051626441698a3b013e0c5402b80c5090e0444090811f1af637ac1008389093a01044ec807312ae068419c8f6b075e002c78285d9024640842838fe50c1215d408181cf1e32186c050808f15522ac4579408f8b1e023a050cff9014205a4304857505a61f245798a050b26080c0f582c7113a02ac05189e309ea2abc183876b022902865148d69086a02bc2de83a11136187c34c85a104f218e4186826905e6122c80c88c30f163dcc7af80f50dad02167af85a11ee609e40424083814217a43b44075818a05aa037c0c900de0a2c08284b1095e020c5ee8be908d20f3c34a807481930a2c5f4810500de020c5ee8be7079e0324145808317ba01bc5f48105095e26945f0822e819303245f485e9069a22ec3f640c981d62f72042c6390f161bda037c08317ba0a2c5f3806f063e0412037c06f010a2fa4145808317ba2f9c08283cf17c211a4064807480df020c5f0828b020a2f740428be9079e06540f28be90bd211a403782fd0cc61a5404089a4810b01045f3828b020a020c5ee8be117d217a41b4893f079e036c3048575010a073c145808317ba2fa45f38369127e18242ba803910ed02165ee81e517d2056c04281bc820b2fac414827a81b72fa418180da80eb2fa404680750e51020e041828b10521e1410489a70e26040426540f5815e092a050c30509621fb419388c0810f080437e826c81072fa4041819f17c1020e145808317d22fac1e7804113b20c1404380a1020a1fb407a81b0820b230407ac57513ad020e5f48beb079e020c318835b17cd020e14580c517d20f3c23480410bd22764182828f01ea021c0508be7090e015c487862d0c4e0e5c30489810aea0acc1d581051542020c2998108872f289c4ea4273861a4064139848b05e50e5631e838706ce3fe21c2cfed07090a6e7c4829a871717dc80b43878f3a18ea1c2c79d200d0dce7bc8f8e86df3ddc311436ba09a142a1b0d04d06c10d7e826838a861b413c2854309a09e0d82179d04f071507362398bde82cb22840e640d1916a034200dc01b14fd054610f892c810b08840424013802605920a4c15102910b661798be281eb03d45f442d586be2fa20fdc4a903f508461088be884170ecc1d84143801a082a09fc13f02850b2631282c8833f067c5f5427d815e09f2152c22709190a861528be6815f02bc150428b85162fac41485d9172e29b45f4884908d2) (q (ReplayFast.packedGroup 6 0x2f8c00b8bdf000e012c043803d132228bc0c8893f01b2148c1b786090f922f742ba88830d521bc430a404997c6005c5ef800700960124043836f17ba0e7a024c0070096281a01ec0ab17c6005c5ef804b000e11140438be70192220c0248835007903265f1801717be012c00387130e2a03d205fc93f02821aea055c0ab17d102be15e815f012203ec0a540ab97c6005c5ef80070096021c1028be3002e2f7c0258a33000d021e53985228097021c5f48991000e28bc0258be3002e2f7c186893f032207fc441879b0f922094426813f0b02214c16d884e810f012c5f188830202067a025cbe3010e18c40258be90bb212a4055846b0bd616ea055cbe3002e2f7c00380ab0ac600fc0fa40ab97d207fc5f1893f115a0c6c588879b0b66239433b86810cf21f4c0a487cd107e08a2043c00717c6005c0248bde80ef3c64150404b932e2f9a024cbe317ba22b449f8b110eae1f24537836511c901063158587061d002e6ff804b17bd001e5f180070082002c5f0404197d620a44d884a680172f9c465800b17ce01045f1801717be085c003800b17ce01245f485d900ed0106020836917cd01060208be880ef0d441ec866300ed01261a883d707aa0b2423d8663020a161c024407789520cec2b9803f18b60f6c1ec80c308d627142ee821d0b0e1bec057400b97ce232c5ee8be3002e2f7c00580c9115a0c6c59582d90aa2209c4e888150aea16dc5f3800706720f3c02081b080172f9c46581450a0e3c145f1800b1cf6005c6ff8deb04322f7c5ee8535147202ac4b5851d000e3dac1e78f550a1a2f9c03988ad01d20ebc10b81391af63f9411c813500ee25442d080871ee609e40a38ff9118618f40b1813717c6005c5ef8217000e111c21b83dd16562f9c0ec80bf0236215c1dc823100b2220c50f81cc826f255c184826905e604dc361829b0be207cc1e9416397c62f7400388ad01d2316c199414797c62f7445680e90c2d051600383cf17d101261a8833b07ae0f5416480490cc618ac082413583e60632082c3510ad200fc19d83d708ea0f543af82b50f421a2c1f783e507520eac14a814d08cd02fe0a381450236215c1dc82310209021e3c58f6b1ee5001e5f0800708da2f9c19c88a4800f058c00386bf17ce01061d78be3002e2f7c7aa800b1ed617642838f190c3614340ed88830462231405f803f010e3f9409a8be3002e2f7c44188c504620c344c88217165622b418d80410b66209c1b08815146a2c143d987c10f76281424386a9021601643ed86850f2e027c18a8a3f05da071c498836b0b8e247c54a81d11116078a09acded17c6005c6ff8bdf042e35ec35b8f6b0a0e0ebc7aa8f191e0a39ec0b380ab12d6226c34c85a10016186c28682790ae600fc728812308da0ce4062850510ae014412386d312a23dcc0d783d31ad204d205fcf6b0a0e3d5478c8f051cf62f7c10b8d7b02ce37fc5f180ab12d6226c34c85a10bb22f7411c80850da63f944a882791ee606bc0f983d2810f0c344c88b2b0bc22e0c1bd8a5b017e257450785750692021c40a41db97c6005c5ef87c9144e28120d7cf6b0a0e0aac2f8829b06b5058e050804517cd03f6012802e81e32e8436640af88da03143328370808b18c424c400797ce0da40038be3002e2f7c5958217008a2fac1178be708ea2f74456808505b216cc441882704620d842ba8339018a215c1b9404597c6176435f400797ce0cec022803f0f420eac1d486bf0ebe0fec1fb83f905f211d45f1835101e206bc5f5822f0592198c405824b0c5602bc37d8295059e0aec003404597c61afc5ee88ad035e2fac1178be70676058c5f1801717be1afc5ee88ad035e2fac1178be7067607e411280fd110601140ed8be3002e2f7c09c8bdc83b7076c2b0875b0bd2076445e8267062206d45d087d50f9e162c370404597c607e41128bdd0d7e22b40d7804481fb2f8c35f8bdd115a06bc0fc822504962fac2df8be7045e0cec23a80fd17c6005c09c8bde81fb076c18287cb072603f41d48625059e09aa0fccbe3002e2f7c5ee8be70d7e22b40d78beb045e0cec3228551046203f409c81db88ea15841b941af97c620a407481ae82832f8c0fc875882732f8c1bd8138800f15a42338293000d04e60ed813902821c4c472438b854e028a1c3c3af12a10d66236803f0672238a15bc0f917d1086e5ef88d10435092e1258bea81f30adc28f408d811a190c07c82c506b1012e5ee8deb00950b6638a87130f920b6206dc03f0ae6040c18080da870b26441de43738bd21da455087ec86df24fc35043198aea040a11cce5117c20c6411c422984522fa2043c6cb010d0b365ee867b0ff21a9c166436d8ac6057c5458180859b0b345ee41f98e261c540fc42cd8cf60b32114ca2f04510cc65ef8b2b04690cb625d81df07d90c660b38dff17be2f746f585350d6e253a175c5070c3906be5f5899d035d06860d082ea81470e1405183190c7a0cc4134835f065a40541c584431fc9080e4c6839c83db1684101850703d90d9e14582031ee60aaa186ca4509f50b6649a8a34812b1acc4ac408381060e147fc839506ce0252051cff9061a0d9c05140c99656296c064408392ea18f416c826906be0c7c3e88082851f141c14742c197d20b04171870a86b70e141ca82f506b609a21b5c88715b2168a04ac2d9063e02521b0cafb15ee) (ReplayFast.packedGroup 6 0x2f82008cbdd03320252007c00f00220d54190409597b22f7415e836c808b2f640628045000e0252022c11b00362f74022875317bd01165ec804517cd04d61ed883282372f9c5ec863114b102363ee811b051a0f8c0f8808c807b00f45ec411d828a0ee207ec46d04fd02a65a984e8806b0a0c4a0402989e21af2000cbe100021c445f1400197ce01d41a580cd00522f8c07e8001012a18c438a817d08da15840548301074e0de401a83c103ae109417340a988da17ac11e844f05ba03ec0548682812b17ac11e863108da03ac04a844f05ba03ec3418be7015300d41e040958ac211b41a085eb09520c0428284e1006a02e4076850102ae0b944198806800300a45f18715019a006c5ee8beb06ba02545ef800100062f9a000cbdf05a600045f480cf092e067204ac09500ea2f9a04ac46d17c61c540148beb06ba03f444b817d044a28945138a1f019a006c5ee80a9089e2e5c09e830b12420b7c3be843d05ba1a0c0da87f90fea0252054cbe30e2a00a45f5835d144a289c50f811d16922d1409e8921060e02a438b81e713d904760148be30e2a05f45128beb0616204a082c35d17d503f601e8342805303f45f18715094600a4318827c81fb1c4c5f140fb843e1e3a075c11d0ee9034618389cb0ca9021e08e8778808b18c44cb813517d100a65f187c9010e2f9c5f18a250e261c54014899717d2289c49085b508c617ac37c804501fa03aa043cbe3144a1c4c38a8029010e03ec00d8bdd17ce2f8c51287130e2a00a44cb8be900062f7c3cd81d7144e0b9406840fb80922f82068cbe701f603f2054c1dd13d9021e5128be30e261c5408080298fe62faa00dcbe317b2006c5f580d1003600a4300808701522f645f5803d057a2f84111810517b20d445f3410585ca270c0a885d081a32fa44cb8be68153006c5f584a900362fac01486010c6216ec5f0408780522f64300801b17d618c406280d1013e066c235822b08f616ec5f0402997b2006c5f5803d057a18c401484a9020a109c1ec8087015200f4055822708922f9a082cbeb0bd616ec5f0402997b2006c5f582bd0c6203140148bd9053e006c5f5803d020a03445f389970306191c3db8179047e1b5411982408053295c2b4803f08f20b745f38351008a0f042358028823f00fc2368a170dfe1ad2064c28d0116059a043c039023a26ea016c2bd007e218c1da401b97c22f9c5cb801b005a0974082827b035a0532016cbe1005a16bc235842717b200f415e801b018a06c406485c90b5e17341ed83d908d62f6401e82bd0c6204140d88a2f010e16bc2e68bd9007a0af4049815f0489021e043856302be293c09d838f116206fc49f85930dfe2c445a58afe819315a401f8863007e0af411e83b4805b2f6431881b103861e245f3401b97b22fa400d899717cd006e5ec80c5057a2fa4234809114be2f84082802d0192047c00d402d97d22f6415e80910d462f8200dcbd9057a00b4334801b039d047e4148b7110f104165ec89a717d600f44d58991032e2f8200dc67f0936006a068cbe102a610bc5ec80d1018a00fc08d868281a32f6401f81530c521114317842f020a2fac4d380c5057a20cc0688bd902a610bc06281050362047c5f382bd012200fc2b48beb02de1224248845a823f041412e8be881a300b40c88225105211e4294811f05ba0524109852d0d721a2c17d80d083232f645f589a703f6057c15e80c508f20f8450081a1030105ce0af83ba82a72f840828beb134e06c45ec8b9717ce0d4413d822502a606b40a641538ba603dc15b414d97b220a415e883b1072089401680e103122fa403a87a500e500a601482a4820b0414318827c820b2f9c0e3819117b200f45f0810507b60f642358223057a2f7c03a844902a612fc0a6824d039e295c41a8086820b071c1e78be917b20f6c1ec846b086e26ac5f0822303222f7c38888d1148e278c4f4892313ee07340e389ab079e06441ed83d9086e109c5ec863103622f9c5ef88d1020a1a1c0b98449054a05dc5958512820b2fa452389e913c6248c5ef88d1007a06bc15e82e3020a2f841118059042a0e642c3820b117107363a58be708921f7402c84bf029a085415941c797b218c40d881c30f122f9a0e1cbd908d9065e06282bd17d2065c2348a6083630d2c5f341af8ace0afa0cbcbe908d224a20c6c18d058d06465f08bd903222f9c2c48075018a1c3c02b82d30e420c8a0c8cbd9002e1c440af83bb032222245f4401f8032007c010806a832300fc52b8007057a15a40cb81c30cae093411189dd17d500b60d7802d17b206445f341af810e069c30085fd17d226444dc41ad94da0b7a0d3c56302be2a140c0402d97b229cc254852b17d608845cb89a7134200b20c8c34b004a06b203ecd7b024601f20c6c58917cd05fe0e5834713bd059e28882430c0208942bc41638c12052e43786c08293057c04c83f081af035c10841378aea2c4409b4147934e2faa0a2c70705b9050644a869d04c504fe4f78a43062904e64a88170826f0ce4081413589520d2c1308be2820b2cac25b40fb96161bca07bcbeb0dd2120a00bc01717b103d678283af067a186a074c2c5066d03665f482fd03d101765ee82bd0072017434140c98116046c07b40ab8bd62a7a053c0a7152d021e45a80dd02fd005e00b8be2809712a441640498bd6069a01ecbe10092)))) (q (q (ReplayFast.packedGroup 6 0x152404b41138b26044c17f811c80db02442f78223081610441f5809700da04c4096824881af01a423480910bde0f3c06b411d95ee2574437896c822714f42a58742821b052c57b40f997ce01a401e82230bd603cc3be82c5039e09c411880c510ad03ce111827481a32fa410f871f01431c0424d407f858a2492034c7ef141201a440a807f003628145ef80a117b209ec112814717c226e430082bd003e2f9c3be80e102be0d645f4843d025e222457981a50b2603140fe82d3021a022203fcbdd01422f640058be90fde2824034881517ce0ce40a38be11372180413d82250efa04ac58889d902ce00c457f8bdf0b2601fc07c8bdf17d211a40348be703a6032c079805502ca04140f7830701a21c5c21b8391023a1efc20c811282572f640058be908d22f9c3f78339028e2f844dc8601141201a440a80a10256260435f830500560e9c2228437088e230422780fb037904ae0398be6801f069c0e7400d8c622f64006863117b20f3c2f7800f0255036e1d380da80d72f6400b806a82ff080c5f3405d80ba2f62041c17f010506861e4800681d703ac5ec419f846a2f7a09ac13517b1010616b8040833b0b34003419b85ee2f62034c069141506663d780068013088c00484f0832f0e1c5f340a1807a02820c5c1c5000d030e0618bd881bf037c15c82c3076d060e31c8183063e062c134419587ba29f20c8ce0117be005c71d8256800f001c5ec418b86be0024179404580120112005c00b17d5027604e8bea8313107c5f54029801200a2024c0090091060e00482f4811f0024047417f80120d6a0beca3317d505e64118bea82df00240cf403180622faa087c10f17d5005600a8bea81c303845f5416b80120c420b3c75317d5054e1898bea82a327045f5414d932a2faa0a4c00912cd051646e8bea827f00244de413d8012185a09bc009066504be40e8bea825700244054129862e2faa08dc0090ba1044e2068bea822329e45f5410193462faa074cb4517d5035641d8bea8153298c5f5409b96d22faa04bc0090ab901b6004832880d329dc5f5404b94f62faa022c04b17d500b636f813e80172654036800900162f9c0018bdf0dda24f44a1835d094d002e782800917b20cf473d8a6d101a38ec04b8dff04ae0cbc4b5851d17c20a44728809b1af60d1434f887d1e321b4c1038be7075e0b84147806d00d20d0423688a70aaa00bc2438109018a2f7c29a85611f2a2e5c283825d013a0b7c7f2802d01f6123c6f5800b032a09dc45f8f6b1eaa0f4c2d085f1008a20141c5409b97b2025c5ef806d066223444ed8be701360024536880d0139026e07e81d9172e0a1a04bc06d00062f9a034c06d00d21d4c0f5406980122f640368a6d172e2f9c0018bdf101a0b7c5f08121013a158400080c50682040c03980fd05ba0624106809b0f4601a4138406d80122f845368bd9012e21140368a6d00122d9408a406d8152235c5c98b2900da12d45f3852115f609c41128073026e0b140c4899505bd02a604b884514da0f1c0048be117b22e5c4ca81b3024201b42c2855b0c9a20e416d83c317ce101403980d50ab2232409b80a881ab025c53683c700122e5c036864d132a156c5fb8be705b60fd4491884505be2f84090809d17be0354106893b090d03560048b97132a025c09f806d04e21ce2054cbe1058a06245cb82de812f2f640628be7090e00245ec8a6d012e2bcc1a78afb0aea14845f38103000e2f840548009044a2e5c25a40a9972e265404e806d05be045c089820d01a902765f08a6d17b22e5c4ca812105be1df204bc00917c229b45ec8593165607f45f38bdf002e1c845cb899504ba048416f877d012600ac243813306fe199c08e81cf064e02dc05e816a81272f9c1a78487023902065f38103074e27f44fc406d97d629b400a84b480d70d3415e82230bd6062405581e513361fb40bf406585ca02040e5400980122f9c5ec88ca808b2f9c1d78f191e0a2f84148887d0da6254471d828907a6141c168400997b2002417b403397b204cc0e7806b022608c4074400997c6002401e85eb17b229b4080803317ce024c022834f1292251c1d1835d050a09941188be10312040c178852f090e2f9c5ef80570f2e0e7403282b302ba025c21e4045812601145ec8a6d00da2f9c01e800910462814579802b090e2f7c2c9866703fa1d345f0879717ce17ac11e809b013a0e0c0e7839d060204aa049c03317ce01cc5ec406d80660114536803d0bd62f645ee865b057a057c01f857317be06e40db8a0517c20d3c5f38223049a274c23681a2806701145368bd913b2148c5ee8bdf006600e42b98876806701144ec8a6d0a4600cc1118be0806700f45ee815f008a2f645ef8a6d127e04a42f5838f00da024c3048bdd015617ac2ba887700661fb44c286c104e61e42004cbe317ce291c38880a917c21edc0228bd900e629b419c803d0cb6193423685eb047a088c4ca8009078e0444022871101522f84536803d0f6e2f6432d8995078e002432685eb047a088c010820d051a01ac0c585b30b9e06a416182b9107604bc17489f3081a27a41ae809f0e6a1a4408580e3135104460e78103026e00ac2b5856f13f2206c5cb894706ba21c451688b316ca0b6c43483f51002200c0ef892315661cdc49d848510cd02a65ef80450e2204440548a0481af035c2014045808a) (q (ReplayFast.packedGroup 6 0x50c3f684cf0f51024e5ec87c90069023e5ec8075144e00d2042c10300e603ca041c02b0fde0214041822505de12d2042c02b17b22f8c00582bd17b9020e5ec846d00562f8c005817d17b22f7401f8573000e057c0db87ef140a0d3c5f088b1013a1462040c0a7109501b615e815f049d01865f187b70055015609e8be08097094c28685a104f2060c461878b02723dca01ac00501f100ce7ab8f6b055100ae5f3819b006a2f7402a805717b21afc4d58be900562f8409083f28057012c02a8bd900c22fa423a85fd012200cc5f08be300d2025c513802b00bd00ce02a803301022f8a019c03500aa2f640308be900da012c35f85fd17b22f7402b8be300d2111c21b8a27002a2f840158103006501b602a8bd908821afa025c05500962f8a030c055127e00d45ee8b110c11015e003803d017e2faa02acbd90d7e2f8c5f48f6b032a0f3c02a85fd17b23e547f280351bd608645ee8f5700ae3c140038073075e38ec06384a7044a2f84728832f00760a4478c8e7b01ea25ac286889b091e1a642d0880501061f8c7b989510da621f4158869e80af00d45ee8be9079e015c0eb806080af2fa41e7803517ba2c440c483d1032a015c0e581d3020a129a030c7ef05de06cc1e1405797b22fa41e680d880ab066c01a8bdd02f201545f38bd917d2066c01a8bdd069e24fc234810f114d01565ec819b00aa29f435f405597b203145f485fd01422f9c0368bdf002e066c01a8be117d22f645ee8179069e02bc030806d17be2f8c0cd803517b22fa404780a917c202840578be717ba05e41a78b0b139e0b142e7823100ae00d45ee819b014201b45ef801717b22fa40548be1015e2f9c0bc8b0b139e0154042819b17c602845ec8285006a2f745f4809108ea0b142e7809301d2026c0bc81d3020a063c0a981c9015219341fa83c70fae0c141fe409381521842042c3f30125015e0428be7090e015c39c873d0d5e0542042cbe7002e0214243877b0a050186052801d00c102965f08be7002e02440528481022d02be5f48bd908ea02442be80d08143066c5f18015094d025e10f80a0811f2f740bc806914420054177826c80c302442fe887309da0182042cbe70672121c02b817e81031c44034406d806a2f74585820880870644399403597c2010c5f483cf006a01b400b8bdf17ce00f42f48bd909aa0314117852502aa2cac2fc8303015d01b60218be9079e2f640c280ab01b219fc0e5404380862f645f48091057a02040af846901b207a41818be109361ef42278a5f0189012e088804b00d9020633f8be880db1e6c034404397c629f45f48bd901c2129a01acbd917d20da45f3402382d20a02001cff900d217ac0028069007a01b4034803d044600143498bdd089e07c407c80350f6e11b4302860b17ce083400f80b105860ae45ef87030006008c52d8b0b11de2a041a7867280472f9c01a8069007a088c002869317ba03e410680b117be000c73d8e3b1bd60864063832f12d6182c00f82b90c0a1edc161870304e2231c700844f03e211b447e8991148e2e8414880fb00863f947b5850717ce3c6407a83af1e0a226c14c82b905861c0c04583851322291c28a834f0ce6039c54087b50aea2c3c4918635065a0cac1828f550045010e304839b0aea2c1419c82db06e2020440089e90086106c39a810a810300ac1cd833905b6037c38e84e113d20b9417d809f0d8d01b611e81ce806b01a45f483cf0d7d00165f38005090d008e01e8e3b087603bc047400580d201b406b80350046025c06e829117ce3c645f48f55127e18347fc80db01a60e9c1958923016e02f401e8e3b1bd608640638be7127e0e9c2708575201a18347fc8ba117d2141c7aa8f1901ea3dac28689911e0a07040028291143a11b473d89ed0d660dd42a08043010a3804399896b11361a642d080ef0da625447b9878b055e060c4618fe514b60202077c219147239ec43e869f1ca1021604285e70dc229cc2ce85eb14d1036e28380f51ed6143478281c1004201a401e8e3b17be37fc04282571fca255c06d8deb043229543998e510d3e09bc73d889b10fa1a6436985a112a209e47b98251030503765f38035127e036c5ee40d3806a24fc5f383a701ae0cac05b846d1295025e01a893f01ae01a411185eb010229cc08d40459cf621f2011cbe7006a24fc010802301f900d65f380210046025c07e809701ae01b45f4899117ce01a401e8933003606945ee8b1100062f7c51b8889006a010406281350c62088c2a6857b0bd6011409b809907b200a402980b9039500d62b2870700a62cac02080c50c62088c33585eb008a04dc04c82e502ae03ec17384f904aa097c09380348173055c0f080fa812f035c0368be900d2264404b85930172276406985eb01ba058a05cc59301722f9a04bc06d17d2035c4c88be7012e02e403485650a6e1a6c5ee40b986322bda04bc0ef017202dc04b8b2b09c22f7c269893281df2f9c07781a5084624cc1d381070eda0ddc06e8334820f15d430440ef8e0e07f206bcbe7067101b65f3806d074e0ce423b806908d217bc04882ff01760f3c20440978aea1822036c06917ce11a404885ef0446164c04b80d700d22f9c234803d012217bc1a7893f10aa1d0c1b1810705e229cc03683cf0811025e04b80690bde03bc06e83cf0811025e04b83cf00d1025e089810d0a8a) (ReplayFast.packedGroup 6 0xbba024c0030299011600180688017000c005404380061fba020c003019100fe00180f6807b000c05140398006129a01bc00304b500d6001825c8067000c1c0403180060d4a016c003006100a60018296804f000c2414025800626e2011c00310f1007e00185d917d5007600181288037000c53e4019800625da006c0030fe100260018342800f3dac0f68170800b01dc019400397b22f8c001801517ce232a001cbe70bd60014001834b17b211bc14e4005800e006c001801917be2f8c002818b095200741e78be9032a003400481a118e6150c160400780362f740028007000600645ef8b11033900160068be1000a18c45ec89d3026e113c12a825f018a121c08c401d80922f8200dc00917c211ac024400d8036001c001834b17c2088c0068be9001201e40b0801917be00143188be317b212a413e8049133205740af83d905ca2f740c58695004e22b40dd83250ff61fdc00e82870d9a06640168a4b1261007624389188037000c1a58be1044600345f4800900f200143188bd9095209f42f580491332057c1ec82e517ba1a54013848708aa0074001801917be2f8c46889db0662006a00ec0e50771006e5f4834b00120b8c36683f50a9a198200cc34b00122f845f1819317d2088c006400397c205bc5f4801b17ba00245f1819317be2f8400186010032007c01282231322291c46889db0039007e5f08223003e046c4e1816a803f006c5ee8bdf17c623444ed8a4713222e8419886cc803b00245f08553003900665f08be317b2000403a8034800700645ec8be1000218c45f18137027a01cc001401980122f8c5f4819317c200f4111801b17ba0d2c002863117b217ac09b80990092182c1ed8447086e007c183890d1226009404280fb05ce082c12f844f0a76021c5248018803f00f45f08be30012006c5f4819317be012421b8427088e0f6c31881370c162f6404c85eb04fa28bc4c8822317ba0d2c00282d50f32061c4f886e1003e01fc02d401f804a021407d820b04be113c04388d10032086c11b8a48801312a40048be6803b296c300881702361e04078400980120d2c0118be917c218c45f18261003e001c00e8048803f007c0048be30696008c5f4863104c22f7c4688b2b17c22f6411185eb026e01244cc83db07b202e413e869500ce20ac0cf8782803f2f64236401d97be2f8c00e81d70636007c5ee401d97c6192c0ff8bdf11a22f8437281410d122f745ef84a9165611ac1ec83db17b2105c0bb801d089100261a58be1000a18c45f18bd900ea031401480f911021f9414e8471043a0022014c48717b203141a5863100021144440829d08e20874004c63117c20024020848717b2031401b8075000a00a201bc22317c100a65fa8029024a014c0e7814f05c9008e0b78be0803f2f7c5f188d1095218c41a58bd9079e0f6c1ec846b05ca2fa409d869503a61bbc325859300b20c74165401d845a2022002cbd917ce0014465401997be23441c28962800b2f64000801d17c600145f04017821203ea00ac04f003e005400c8bd9007a02ac15e815f0bd6018400b8bdf007e083c2b989a503ee1ee40e78301130a13d4076803717cd007e73d801700322f9c5ec801f00e6255a00fc6711ca23c645ee80171e0a0184021896b113600645ec833d003e28345f38015009e01547fc80570bd62f7c71d8deb1fca00ac01188190da20df4028843f06023dac1c28d7b04021a7c02286d300963d54236848701220f3c20480bb1275008e78c8bdd002e3c14030804312d6226c00c801f067a283400a804f00aa3fe470080ff00ae38ec6f5802b01de1b4c01c82e100460f4c45f827712a5008e07f8fe500560a2c17582790306230c7b58366803f2f645ee8057009e17ac11e8be0802b2f9c5f0806b00c22f7c00a822300322f64243801f06722f84111860d0b2205b200fc01f000a01942278be100c22f7c5ec8003004501ae00b807317b1019600c8bd9000a073a00fc7150e2612940668015007a00645ec8a27144a23bc57a82ad17ba15d442d82bd08da1d2419c850511d20dc40e7830702b2047c33e81b6802b00ac03480150c9d006602780170bd601845ef801917ba2f645f08223041a01ec00f857500ca2f9a00fcbe1000e0a342f58bd900f6088c0f889d3003e0b0c15c846d150219cc03584c70236038c5f3406b97b2018403d8bdf00ca2f9a010c34311622f8200cc01717c22f6400382bd0116008400c833f119a126c065871e803f088c00f404f80c22f7c0158bd90016196a00bc02b03fe2f8404b808f002e2f744ec8be717b2232a01cc2e1051d005e5ec806117be005c2f5823d0446075415e815f018622c445c8be700d60d34041801d009e00e43f6862d0236082c0ba825500e202242bf889e812f023c015810101aa129a047c06117be2f6404786091622196a049cbe703960d1c1cc80b3016a051408a408f811e24fc5f38bd91195023e4a180c10055021617281488107005c055834d027d01865f3808317b2232c5f18be701062f845ec803d00aa17ac0628487010a2f8c5f38be117b2148c0308133012502160398339010a020c5f0822317b229cc3e480030235021650285e7011e1e8c042406588da01cc5f080170bd608f41118103010a045c22782b90586274c07d80970c16181407180df09c21c7417d8064812f17ac5f082230236))) (q (ReplayFast.packedGroup 4 0x33c013804b006e08940008be117b224241e686010db20314243834b074a11a454483f3011a00b413f400597b2011c0278e7b1ad201f46bd838909b238ec399896b0826000c7ab8be902463f9402b815b0b06003c6ff8007000a123a003c00117b22f840238d690246013c73d8d7b00062fa402b815b1bd617f47f2807d0712136471d873312d603147b5848706960e944848f57052201d403b8007100a008c112803b1ca2004c0cb8f730fc600f40168053054d008e0008bd9009e000c5f48909003600e200cc00f17bd00560008bd917c20314484801b079a033c5ee804506a2112424d803e801f00045ec8be117d217f4062804b1212006c1e68091019e11a41a582d31476063403184970bfe027c00a849313cd001e5ec8d69024635ec00380131ca1000e001800b17b9000e5f08bd900320af4027807502be010c0258035001a003c001809c801f0b7c020800e8033006400480490045016e01f8bd880b32f845ec8bdd012206ac04a849b051a01b202bcbd902e62f8202ac00117b20d2c0bd8860808f3e54000c00117c501165ec8bdd02be158c15e8469012217f41ab805d0e5202b40d3823b039d00565ec85fd01220f7c02381cf089e0a8a000cbd9008a000400a405380de17c2010c0030041013e001804e80a3000c049404b8006) (q (ReplayFast.packedGroup 3 0x2f745858027005a18043a1802f0a06007400480eb039d002e0008bd91212006c01c400997b22f8406287dd07ce0232003cbd900b61122002cbd9001a121c01a800b00720094021801f17ba089430083510ac6057c15e802104b214ac0c081a7002206fc040854d009a0142001c0050012013c0018a73009600c402a8be8800b013c001854f17c200045ec804f000612b42558a730d4a006c00383510892126c0028258800f00045ec8487018a013c1a583a517d2002c5ee400580960b7a001c00117b2013c0018be91212006c002800900710016027800317d2005400c800317d214d4002800117c22f6402789090036) (ReplayFast.packedGroup 2 0x2f9c5f1800300020014027400197d200ac0038bd900020d2c23488a70a7e15542a78909079a17f402c8029005a2f840008bd9069611a424380c5002e017c281400780022f641a58469114e14fc2aa890900360f341e880c5090e00cc0058225000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000804000004004001000000000000020084020000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000804000004004001000000000000020084020000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000804000004004001000000000000020084020000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 77, 86, 91, 101, 156, 170, 182, 206, 215, 231, 235, 250] 0x400088000804000004004001000000000000020084020000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
