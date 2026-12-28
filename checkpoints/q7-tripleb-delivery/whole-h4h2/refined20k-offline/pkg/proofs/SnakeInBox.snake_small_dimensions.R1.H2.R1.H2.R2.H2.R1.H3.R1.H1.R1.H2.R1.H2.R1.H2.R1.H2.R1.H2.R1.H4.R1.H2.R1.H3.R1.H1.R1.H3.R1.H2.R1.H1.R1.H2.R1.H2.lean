import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10e1d1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b234464889)) (.fork (leaf 0xce19431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239464869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c698b3)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdf5b736c)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a31461845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x120890)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb5563234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da334658c5)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f88e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c4f897)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1021842e859) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11d80a)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdc5b1360)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcd593242)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10e1d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123816)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021e42c839) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc3d802fe)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x105139) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f42e83d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcb58f240)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba35469855)) (.fork (leaf 0xf21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20230440841)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x15626c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x109159) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6704e)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc05792f0)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e23c4580f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12681c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e234466891)) (.fork (leaf 0xee19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x129822)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107151) (leaf 0xc357f23c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1be35c69857)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdfdb836e)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f460881)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1288a0)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1722d41c835)) (.fork (leaf 0x15629451883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x15623c45883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd5da4346)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c4e89b)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0x1021842e821) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5702e)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbf57723a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdcdb2362)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043e879) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xce595242)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe7dc8250)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045c8b1)) (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e27c4b817) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8d1)) (.fork (leaf 0xea1cc32855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1246)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a2334658c5)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4d82302)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2bc4f88f)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba372)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa33462845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121812)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ba354668c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc778df)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea35469855)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1942a845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3446688d)) (.fork (leaf 0xca18c22825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4781f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc8589310)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe3dc037e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x72064)) (.fork (leaf 0x17a2844e895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x1131a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdedb624c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc758e3)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0xce19431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239454869)) (.fork (leaf 0x106a0b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e638c69873)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdfdb824c)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc60881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea35462855)) (.fork (leaf 0xf21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x128820)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf61cc1d833)) (.fork (leaf 0x14e29451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4778e9)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10d1c7)) (.fork (leaf 0x1021842e851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11d88a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x105145) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb224a)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcdd94242)) (leaf 0x1ea2f45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045e8b9)) (.fork (leaf 0xba1542681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1df)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x123896)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d63346584b)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63b47586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc4581300)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0x108a0f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b22644a889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21e434867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4748d1)) (.fork (leaf 0x19626c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da374688cd)) (.fork (leaf 0x1ca1d432863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a625449883) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x6a054)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12689c)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394668ad)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x10e1e9)) (.fork (leaf 0x1021e434859) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2b44e88d)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe05b924c)) (leaf 0x1141b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c460881)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x102a03) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcad8e240)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d21c434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x16629451883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x19623c45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1a432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4781f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x102159) (leaf 0xe2dbe37a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1021842c851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x5b036)) (.fork (leaf 0x1ba2744d88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xae12423843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c871) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xced96242)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8a1)) (.fork (leaf 0xea1cc32835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb4d62234)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635469853)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba344668cb)) (.fork (leaf 0xd619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f80e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3544e895)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca33462845)) (.fork (leaf 0x10aa13) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2b452825) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x121892)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394668c5)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15a2444688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca19431845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x120810)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe45c124e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d232462889)) (.fork (leaf 0xe619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11e80c)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x10d18f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdf5b724c)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a2263c389184d0ede1db8c20896f0edc60f44b5876e3072259c3b7183512ae1db8c1887730ee460244a58772300a250c3b9180112561dc8bfe890f0ee45fe447980162fd21e7c3cf174511b61e78ba088d70f3c5cf445f879e2e720ffc1ff17050f161e28b7288bb0f145b843cb87962d921d8c3cb16c50e465aa839107622d1a22cc39116851156517883088a728bc35d4451945e16f20a2ca2d0289028e51680a2809b28b4026444b93ca17cc3c2444794660274222c42901bd10e6447841f07cd10de51c841d07ce0c4c08d843586b60db2219ca3909ae10c61628312884f1cc43538708884b19f433f8a4c881f02a41b6440d81c228ca205cd050002341a204c87510f22932203c40507d90ff60c58a3487f728cc51c803d0636017407043f99466037c02980e287e3248c492836e87a71c24563870687a32dec5be83cd8bea28ea1dccbf906f22fea1dbcc15182e050635c8a35028228fa1d9cc3118660e560b486db14690e26611837d18490e1e5f28be3177229e45dd400b974e002c1da83cf17be0e1c5c98ba31766002c1e781ff17be0e1c5f08bc717922ee45dd8baf17420f445c8438797a22f3c5c48a751715002e1e983f1079e2e941da8b97079a2e1c1e28b7907720e241ca83b3076e0e1c0058ec11d7e2c22005c00b162d0e1e1c38b24876f0edc59743b387662cf21cac39516990e261c48b5c87730ee45b543f1974e2eda1e9c3cf076a07fc5e58bcd17722eec5d38bb317462e541e8cb8316f629b45be439187222cc41ba8b3287230e4459a43cf97320dec5cd43b583fe0f345c241ff879e0f441da83b107222d5c5ac8b51168a2d1c5a08b3503fe2cca1e8c3cb16cd0f3e1e28b74879b0f341e583b916d10f361e28b7687972d7c0018b60878b2db41bb8b6e87730e241da8b5a87130e541c48b4a872b0ecc1ca8b3a87670edc1d98b2c876f0edc1dc8ebf1d7a2c1a1dcc00b16290ede1c38b22876b0e241d88b4887130e541c48b38872b0ecc1ca8b2a87670ecc1da8ebd1d762c121dac00b16250ece1c38b2087630e241c88b3687130e541c48b28872b0e541d88ebb1d722c0a1d8c00b16210e561c38b1e87230e245938391072a3adc75a8afe872b002c5864391870e2c6a1c4c38907223ae475b8b008723002c5874389963a0e1e5168b18801728a4585400980122b14005438580122b0c005438380122b04005438180122afc005437f80122adc005400780122a640054005800a2974003437d800a296c003437b800a29640034003800a295c00340018002295400143798002294c00143778002294400143758002293c0014373945e28ac5244371945a28a4523436f945628bc522436d945228b4521436b8016289c00443698016289400443678016288c0044365943e002a1b1ca1d00150d8650a800a86bf280c00543559402002a1a9c9ff00150d464fe800a869f27ec005434d9336002a1a5c99900150d264cb800a868f265400543419326002a19fc91300150cf6488800a86772434005430f908a001a186c843000d0c26420800685b720fc00342d9907a001a16bc83b000d0b5641b800685a720d400342d1902e000a167c80f00150b36406800a8597202c00542c98d9e001a157c6cd000d0ab6365800685571b2400342a78d8e001a152c6c5000d0a76361800685371a6400142998d2e000a14bc69300050a5631080068527187c00342918c3a001a146c61b000d0a2e30c80068513185400342878c26001a142c611000d0a0e307800684f7177400142718bb6000a133c5d9000509962e98006847b1744003422f8b9e001a116c5cd000d08ae2e58006842b171c00342138b8a001a108c5c3000d080e2e080068403166c00141ff8b26000a0fec0070b2200120fdc0070b1e00120fcc0070b1a00120f6c0070b1600120f0c0070b1200120e5c0070b0e00120e4c0030b0a00020ddc0030b0600020dcc0030b0200020d7c0030afe00020d1c0030afa00020cfc0030af600020cdc0090af2002a0ccc0090aee002a0c6c0090aea002a0bac0090ae6002a0afc56f001105762b4800882b7152400441598a8e00220abc5450011055621b800882a710d40044151886600220a7c4310011053616d800482970b64002414385ae001209ac2d1000904c61668004825f0b2c002412585920012090c29d0001047e14d8000823b0a64000411b852e000208cc2950001045e1458008822b0a240044113850e002207ac285001102ee14180088173057400240b782b6001205ac157000902ce0aa80048163054400240af829e0012056c14d000902ae09080008153047c00040a18232000204bc1170001023608a80008113044c000408781760012041c0b90009020605b800480ff02d4002407b8166001203cc0b1000901d6057800480db02b4002406b81560012034c0a90009019e036800080c701ac000406180ce000202fc06300090176030800480b70174002405980b6001202bc0590009015602b800480a70154002404180a60012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbdc1b647f5947e14ec51f813f076d1fb620283ea8b5728c42d785aa8fc3318439c8c628a8f151c51e4555801215542b840e381c628ca3ebc8e311d229323e8c96b15e6258a3a6c74d16a5186630c8e888f9b1864743446b88d62f6a1e8c3d116fd1c7e38f8b8c8f9728ec41588fd11511f0e7318e6509ce28fa3e0c1d514fa07623dcc4e109a2292a3daca3b080a1ece41588b08f5b35dc1948d788f1b32bc3d68cb08f07371c46b8dc88f0332bc3d98cb08eff0fe41b8477d99d60714674477b997a32bc6588a968ef323945264777813e026c3cb4775929e254c4e344db89b628fa3b9c2c50909064e0c98a348ee30fb455383e68edf28e417084230d291d4646988cf14991bce51880d314be033a349c9cb110a28ea28fc60b0a3d167642485a710c509e636f86e506dd071613c88071465070e0e281c306d911fe2dd8319863228e223cc6f30dea0dba1dcc47f147d0ede2728692876b0dd42ce43898dde1ba41b740ab8156047c1b640e79466103453980e683ff35dc19c8d7880171d443b78389076e0f1460983b900162e9c0ff8baf08f20e1c5e1400b88f20e1c1da8bc717ba002c5fb476f876630f23a8cc3f189912961d98c3a878b12943a8846b17ba0f141da8bc88ea32fcc2358bd9179e2f445f88be514f62f8a235c3c5178a2e9c1e5c39117550f161c881ff17610e4623587510ede0f141e5874d07211dbe1e88b808ea31c7c5c7474d94721d443a68a3316a216ec5a74751946a2d440258b4e8e9b2d3c0248b508e9733dc0038cf88e9334c40028d328e8b28e469f82f51a811c9e6fb842b1bf11c9672c89811cb511b675183851d490f3e75580091d590ed60ff8bb5079e1c7c1da8b9283ff11b439283d103fd1c9638f8b9087a32dec1e88a31010a2df2391cd25147e0b1c6914721995e0894658471f9712027c5c5468d97c62f940c7c68d0d120dca0c5ca35031602b40c7471d8b521c2a38dc82510d51c5e47c88f314991bf600082e70df91bfe503897d12c91bf6151829e8def17b43c246db92d226e44b346cf922e1b364bc89688d97189c2d1859c8d9322342f485e08d8f1894313836e8d8b25dc4b444979c7a125c71f46c394761afc57b88ae8d8328f44988af112651afe4538a3a8d77371c6e488eb14751ae64e28af7139910d61ab84348d5f021c03f81d28d332594570896c8d2f278c51e4695947213fc1b8803d0a8104c61d1813107511a4e162847a8d23246448d836e8d1f28e4214866380860c4a329ca330cc6194c345c66f06e519fe21183ea835b06ac0d6836c8cfb15841f5464b8c9628c2335c1ad00dd199e246848f06e1198651c842b06391976439887d06e5195651d88ad15e222ba329ca330cc60a1432f4651947e02bc05c84808c9b22a451d4649925a28f2105c20b06e1190628283a50c7f239c4768372859f0b3c19f8a4c8c7b074c53481d68c771c9451a4639858a28e231bca3f057a1234310c485150211fa024c0491471187e3478691149918762f486448c371d343a48a4c8c333a0c74289e71475185e3da87af1499185664287770f06271a309c72d159a1caa308c847124625922feca310bfa15cc14182850c8518064238862862f0c5c51c420f98ce31ea014ccaf041e32c2012c60100b600a40128541147d03960728a328c1f22c451d460d84ce0a641b74601883a28e22bfc9f10afd17f651882910516190a2fbc51703ad17d633887451021065651a81951502144a2f1c6a30d35176643785d88bbf276452645dd9cda0e0473745db952209122ecc6731229175e0738a328adf1f742b745d386e6174641288b08b9f1ffc401840c81c328cc53880e08b9b1b644b4409f813e183451945cb9b3636ba2e4ce0306fe38122e0ce8f0b81171e519827301c117161ac83e68b8728e426f831687070e0c74c45c187063a5a215c42b1471166e2cd86648b7b091c54682428b5728c43ee86290c8d166e56686668b331f7437182a78e0a0a9c38145978dc628444b54595883a28e22c9c6250bc1164615782ab0e01051e27581468b1f0a341b9458d8e661cb22c5c96915fa259a2c4c7330e6e29322c3ce3d092238fa1c1ce9307063a522c0c581146516163b6876b06dd15d644985748b07283451045818cbe2b5433043538ae61e5c1a9857f93ea29322bec29506e515ee3b4876706dd157e2af8a308af328c43ee86290c8915de55983e884f709ec1b7457591220dba0cac195146915ce3d08aeb0f3115be3f781b5048915b63928add0e4d15a641288608abf191456a86428ab7240c1f545518e062b74380454b861e0dca2a4c8fb1475151e41589df1259141e2838a3a8a8b120455184828a8328e418d8aa1062d0c6e18d8a388a7f0e0c2a54539884628e2096c12d0d5e28f2299c273049514b63ee86e30a4514a640e88628a4716bc4bf87028a430b9416f836c88df17dc51d40b5947a11bc23b80b5091a0dc228fc9f70f2d146e1bc875d0d421a6a28cc3790d421b7c34d45158352092a289c18f146914463f187e91499143621f85088a171924518450591a21412283c2d9115a141646a83728a071934518450181d603b41b842d9947622a416c88ac89ff0c84193837089fb3acc761440b88163442279c40b1a1d13c62058d0c89df102c68544e3881634221c4c389185d13561c48c2c89a70e2461544c98712) (ReplayFast.packedGroup 6 0xb6c32448c58fb2230e37187d28bf317e42f048b793c2271a458c3cd146122be1618818915b107c1f946218c4228fa151c09b00ee0a8a455c9df122e271a454c62f1005229e47e8a3a914b0be417d836c9147247c490836e914337546dd889f9b3a369a44ec223039d220651f848b0a4e13b241fca3f0a7604f423d483d947e0dc43338133090120ee6d18dbc9073368c6db48379afa364a3d5c45d1acd1e966a88d668e9735446b647458e961d123beccb519911de665a8cce8e9b159c64f47499912327a392cc891949131e2638c7a8e47310c62d43b38766315238fcc4318a91af6271883f1b99138e271883d1b71138e271883b1b49138e25988391b2912ce259877d1afd12ce22e87491ad1117635e845d0966138c68d46bd8e46354a22ec61908ba20dc67046198bea1eac66545f58bb21e9465b45d98ace1de465045678ace1d346454567898e1c9463e44c78956131c63444ab876612ac62b43b3890e0ecc622402f801e00341ba80430a4200ba1bfc8f706fe17622a1c7e5000e17d21c2c7e9070a23e44c489eb142d13f64c886bc89d7284c4a344d5942623c2217ca1311010f6621783d880a310bc028434589d60d12027c4eb009d0ace2a182b28453150c11443d78ace0f5a1c8c39109a90f461c88bd507a21c7c5f544878722121c27e8bd68bbb177430c48419082186244dce391c95226671d8e48912b38e472448939c3238aa448ce191c51223e6f384f0910f370c6ec48839b8a375a43ccdc31bad21d66cd8db090e335cc6c4486f9aea362a42dc4d31ab9102e66a840a90af335c2054855995a3302427ccab1981212e6568cc2908b320c64a400b801631ca26acbd5090d0e4626a8391175913565d48bc0879f3a741e744b79d360f3a252ce9d1d41116674d8ea0878b0f1462e400b878a002c62f43cb88b2311a1e2c845094a135425b83cb078a3042422c4591895210e22c8c48879f3a7c1e743839d220e0a30cce7f0c311f3673d87cc8bbb395c2ee48419caa1772279ce5309e51c9e72884f289e337d427844ef9be613ba2e4cdf10b921c9c6fe45c98b92382241fcdb5107b368441dcd91107335ec3becd650e931c8c6a744d39a42134a264cd1f099112d668e84b48e8b3464259472389c61d143a48d170e46349a3a4c7491a691d163a28d428817339c205449599ca125222fcce308bd1d2e66f845c89c720dc271874b19ba1df4676474b8e9633ea41bccc70f5732cc3d2cc9d0ef3321c3a6cc790e4b3194263cc5309570ecc620448797d20f421d9c71f0766131c2558c0b17ce121a1d9c3b318691c7e5e984fd97522ef21d8cb41076111b659f83b0879f13f41e7846d1d510f3e1e78eb089fb13f438f846d1d4d1c7e1e78eae8bbb177473587251cc117762ee8e7489e713cc73487251cbd13ce2ee8e7289e313c43938e0089e3172470644ef89de1c9c6ff44ef8b92382a269c4d309de1c8c69744ef8e9234f2269c7451a95132626484d30e4634b2269c7491a7513263a28d48896b12d426487231a5513263a48d38896b1d146a344b3896612d43918d28896b1d2469b44b38e8a3512205c40b09661df467a44b38e96340a24ac4f3092a1df467944958e96340222fc4f108be1df4678445f8e9633fa22ec4ef08ba1df4677445d8e9633f222cc45909a60f2c60784b488b30ecc61c43d187a21324259849518190f461d98c368763117c38f83d108ba0ec422c874c8e371e943d487ab0f4e0dcc38b871a8d27143c29286928a73212c29c83e68e3b371c6e486bb0ef1179651d89df0f6917861bb85e50bc11b2e1c28a07142d01be1bb807700dd1b2651f852f0ee519ae4b584e71471191e39a871c8c4b0ddc31286c88c730dd43654485947e263c31c84848bc70de42f1458386ee026c03742a386ee19aa14fc0010546110414f412386f2058409d8122801300242c1461d946218ac30e459386ee164a13fc1c504fd145612985148ae30ea455183aa89bb137400484210aa615c21d3c3ad14e60e9a281ca310c8e2b3c2814835848a2a1412440e181c2039205ec37b01791ca63948a348e5f1cbc51a447b88f628fa408c00710211cae3958a348e5b1cb451a481b8002206a418c92f147915ae1c2856a819f033c51846458c8a28c2321c6431461188e1bd8622905f22bc51d4821915628ea0a2c1410289114e0a084528147027c051481980020a7a40bc8ad1475175600185d4902b0de4091443b86fe10ea368c37d0da1204e1bb806e81a7034c51840cb819628c2066c0cd146103460688a30901f0dd40174191832228d216ec00505b911de23b8a3c88e711cc51e447188e228f223ac475147911f623e8a3e89db121451f4483890628fa240c481147d0e061c084ec80cb000c032469b86f21a6a147c007051d0c5618a8a38901b24cc51e480b926a28f2403c385142d0c7618e8a3886270c4c51c40df81be28ca332c6651465200e1bb85e08cd319a4519465f8cbe28ca24cc0090ae1124e2498499149512863d3857288d71b644bf8706879712842358bed17de2f945f18387100611ac5f6838717c62f945f7867517a22f545df8ba70795200e51880f3179e2f545df8ba7079511ae2358803100e11ac5d383cb17822ea422f871f07a211741d8874d08b22cfc5308b40900f11ac5dd8bbf174e0f2a401cbb9177e2e9c1e542ef85de))) (q (q (ReplayFast.packedGroup 6 0x2856302859292c325844ad89c4942709cc2de46cb92f61b2a507c86505ae218a500c6d9084d08f61608818845b08f411686428b0328cc30585808adb15b451a46798cce1512038c08f00e119de33c8677149927ee17889b9883a0f9a4c2ca350e621ad4397497592ea21aa3a3c32f06e114c62988508884f1cc4353842715961c2a3a1c4c11495180e39883728b1f1ccc394406380c6247451c446b9c6639020d2cc61034a318a1ecca3f026e123c2a243d1995e1edc65843918fc2314438f43878fc61e12188c6050f2d0c2e1c8838707a10b9e2d885af01950ac617582e71335084e6aa8d6a83bb31843a38c6282271f9c22540bf92c2256c4e34059819e0164065408d9b8e0f246e4406387ee100c51d8063147202fc465841d07ce044c51a86d9042627944ef8a3d04a614941228249011a09bc15881dd07b21212109c113146a1b641888253083a28fc185853b058a10044538a3b147a084c47885e50f960eb4473858e87b324a451f4311822628d44658a3b08060fdc129824904de28fc29d831113be28f4494848505610c4651d825313b20c2e51f853b1196100c1fb824904de24a40ac813d0546269a158c2f112fe2612109c401114e28ec51e89d911e214142f24159947e0ee455084828227094c41a40bf837a06fc4c940659c4238ca031ca3900c6094c03281b10366264a032c835048a092451a86d9083a0f9c51f8a3b13ca277c51e82530a4a023407a841d0802229c0898a3508060fdc16280bf091a122c24789290a6a0fdc20180f50f7228ec032847b07460eb41a58097028a01b43dd87b707b102fe16282f112fe261424284e70a7a02fc2404063947210044538a3b02b2000c4788a3d00c6180c51a86d90426260c51f852f13f504563dd8372822728d451e8003147e044c0e889b900fa199a089c12d0b5a1cd423540c3947620b451482b0811b1f040eb8077011a269a05fc141012e1e5c4d3809f00dd0196129840307ee1d0c2708311061602fc1dc848d091e24a408a811313fe0dc407a806501861f024ffc07d132b08643e040bf93ee050405f809f0f2d264e20e89a707cd24ce4978706817f050404b851f134e039405f88128e8728fc23d84ed0282274c28f8a328db731843a18c62842728d400189f7147e1074162853d07460eb403a8667077212140a082130c75180e129883480c710741f381c3130627dc51f82c50a7a0e8c1d6806300ea269c33380a10771056651c88a707ee28041298835048a1b6c51f84e70c0628fc51a83f702b228fc47b87a713ee107416289fe82b3265420e82c5141628ec1d183ad08f613b41a58075012e02c40a28159029a1ea41ec46038c0628fc51d89d9126628fc4fb841d058a14f41f3847b0696025c3db8a0f134d24ce4c1852f13f5180e3018a3f147627dc20e82c50a7a0e8c1d6847b09da0d2c03a8097016205140ac814d05160f62301c9830c061074162852f074624cc23d46db9402094c41a8a350db228e436d841d07ce0bc44bf89928db7260c20e83e705e21b6c4bb8a3d13f614bc51f4933813e24ca507c0770f81282e29e852f13050f660a4837307b2239c1ea460394761414307882506e6180c145879c940b328c501cc8519190ab651a86b50e5a0ab43d04a01947210741f382f305da266a4ffc53d069526e623a8471130226e24c2c98512cd27f651a86b50f3e0ab439649fb8a1e14224fcc273048d275e49189d693d72a8c24049e9995e1eec658463f9b8e18fc6e4428b852a0a2c40b49e782120dc214ec79d053a1e5a4f1c97f12c90a36307828d0c99276651e8917105625dc15544a18d6a12824ebc81d1035274e1318277125126fe51f852709160ee24dcc82d11d5096612c897f084d269e17982ed06d9268e0de81bf06d9266e0d881b306d926666f588a71bd9265e689882d1a29264e4c989669253122c4944995914e174a4c9c9ab12d11aae51e891712ee1aac2a3499184ae0944525469d8d3a1a6a4c7c9f70c16147c14e879c930b268c4b4498393962bf44e4421384261cb24bec82510d60c243074975959621a22e8c8e70ba111be23785f3019525ce28080e8821b2f945f18107021a0dc24b8c69b06dd25be519827301bd251e6df8dd2927f099410a872e80e301c4409493b8e0608ac384493584f22592499c1410f2d24c6235892f95ae1c12496c167146924a62448a4a923f1ea41b941c385e60bb40e1491d87da2aa41f446d78da61b5c1b7491b991a328a48cc5ad122524564bf8864922725fc488c86515da219a487c7a90f3924361ca87069217169c1b749098bce200a155c6490556202a47fc5ad10ca099438245a18b420ed247bc6b50f4e1e7a47ac2c9054a1e7a478c977105623ae431822d10d5174e51d85070a0a17c42e948e98a0a0dcc412882e91c728ec41589ed0c9923862d7898710c5133e26784be91bf28c447d85af146217cc3f386449197094412f82488d2f1f7446545258a4a1a5a46eca3304da037a46dca3b13da1f2a373c36f0dce0ed246bc52f0a7a27121a5c47b0746050404f8572868f0d1c1a58966919b1f64465c6d50fa504460b6816f0869043e088810f14951bae2d283b48dcf1bac373836e8dc31b8436e836e90230a4c14a88109193169c1da4665888611041b642a386b60a8a148c28705221992285ca310bde19b428542db901a) (ReplayFast.packedGroup 6 0x13be6f284ee8e7f28ec31f87410e7e1c72273c4e71471097612e87ef14611bae4ef8a688d231a44375481b8376206a586c46308ce2c32581c25313360922004c98d0011045e2b2811694f7078453d4a17947e28e416284e708f527ae20e82e107dd061e51f8185030e27ac50b49d7908e275a545c81d14751ac642486b0892f38f471f849716051bf65458a3a8b0706fc1ad8582858711041ab82c30df91f3e0db83950f9e090a391c8430e450eae20e82c50755283e4bf8a0e968720ac4bb8862968328f44ef82da967f27944e54b3d93ee272a59dc44d089e0db259cc75b138d2cde02283128d2f1fe43b28696966b378c2774b3382ca2cc6022880e8eab09541278a4a8dd70dbc1c486b70eaa1baa597c3f113892cb648b89df139d2c7644289e50eb2287a375c6a50d351ac62db86ea8d3b010c0724211845e084439745318d621a720e0c1c10a61238612981d4911f20ac47045d7911e22422ddcb1d163e292a025c04b0b7628d2071ca3301c629942eb46f3946201f43794b2b9b9e2ca655e8ddf0b91069e63081a718c5171e51980470b8d0e7e1cf8db2964f01e404081d48c071cd43014b258ff61f4a3b0c7630ec20dba591c2af06e503de010801f17ca2f8c08680f7146219d45194a6194c21c9a590c587147d2c7e6bb8b1b1af1206e348882310352c766bc8d77066628e219bc333066e292a58dc33714712c665198429008e039258bc1430d5e0dc2344c0f30d1228c256dc79d15b61e6a58aca3f091e04e40ac4b13946609b407142f585ea28e2588c929020a042c3334b0f82860dc2586c66700f7074403d81d6954732643c68ca319711c0e2d78702890728fc26c84811546120a289ca311776144a404c053019900264048008841708241054b0b947a1aa43244b09946a1cc435a872c960f262c4c68750892732bc65887810f7a2932077c0ef01e2124c280474389861d0a3bdccbf0ef63264651486590ca283c49f83728b37166c5194b0587a227a41b94b038936292a580c3c70a7d2bfe04c881295f72aec7124af58bde0dca241ca3f09b2120a578c49d147d2bbe2f4882306dd2bb63fd8796906320c451e4ae7807a038256cc6a706e522c63ed85f30c89021604288b0906320c456c880a95cb000c1e1837095c704ec23d4a63825207420c9ca350322298c0c94ae1866a292a56ec03306e123ae077828e85a3103403580de84f70804168827a812328cc07180e1012200f4333430990d623ac184837295af28cc075809301c51fde06580790199163e51a87f70b1d133e26084ce959f23ec51d4acd88522b2604e83a28d1719b434540b383a202cc0ea4ac582820ee2561c0ef01e2292a560c13310292afe0a68370919b1ff4466404b809628e2523c08100f2073a289c30b090e28945e741178aba22aa05dc1170176144a50cc37d06e5266651d8a191041223e4cc888e8b9326642e448438f86210a3a2c9970e8911763e18997076211746b644b5932e12d22fac7c3076217d466744c9932e132242dc99710b50f2e3e183ca878b1f0c1e247ab87621f0c4cb87aa8e9b1f0c1d8874c8bb31f0c1d885d889c70ec44cb87c309c512ce1d887c3132e12cc6c943b387621f0c1d946198f860ec430c484587621f0c2fa8cc8898f1f0c1d884c689571f0c1d884aa890f1f0c1d8848686171f0c1d8830a8acf1f0c1d8856719492106005884488db11b442045dd88da1772279c46d09e51c9e23687269127291c4494891948e2242277c99909dd13c64cc8de909e12af65238e149577291c70b4ab78c5618b41b749019202201a55aca3107ee033a416c82d14752ac6315862d07e12abe09e8814955b0db421a82c307452a9e0b0816506d92a8651e83710cce0aa42384a9f94760dbc543881d0c991bae31386ef0dd52a760b6816f06d929ee51981ed0b6a194a323c6470b521cd453d4a99883a0f9a54aca330852038c206809900860db2547c3230876292a546c7fd0dda1f4a163c2c7147d2a2e4108aed102d2a1e445888d06dd29fe3858a7b95b21c1253cca31080200c40654a77995e088c6584a758cd628fa539c565142220d2538c76513ee271246bc8d70ec929be12988348ceb2f9433a8be294db04b435681d894d728d43fe872e94d3228c1b78823126d29867238e2f1c651c0e3f3870294bf09b41244a5d87621f0c255820f098e1f84628432386460c945254a5b89fe0aec18e43cd905a0f34326459f810a1932068ca31019a29a406843b58b66167c1da4a598f5a35ac52bcd4d1aa929566c08d830f5a35343d243118ff61d8c1884a5392fe24d2528c5650aba1ae2527c2530aba20d224fc49f147d292620085778aee0faa521ca3d13be208c324400b8f8630fc521800a948f383c4938e108f87301c0968c0888db1f0c51c43b1876216c42364997932e28ea522c9031461290e1e583c491d323a451d415f947e11ec1dc815f12510b5e2d3859d05ae2192520c4d7097d28de2db88c8945f19742a04a2d947e0b14515c4d708f528a601c8025101d0ede1db8a3e9283250c4a0837289d313a426c8966944f059c0b48964944b2f940798be294470b1420e83ac92fb25f451d4a218e6a24c636c893090fb21f42a04a1f93ee260a50ec9f70a7a0eb2487c5ff121d286e519866d0bfe19a250ccacf0c1d00de0128037101d285e0c381850905)) (q (ReplayFast.packedGroup 6 0x17e260bc269081900be018802e87e70d6420083f2982b027406f49ed947a20ac4bb89ed0c911eae3d584b3106e304e3d68d4c9823100c2b54c0f8806292a606c7a5106d286620a8a189673279459c4c0b92fa0dca604c3f10d712e0e5088b82942b15ec50a4bf597ea2acc5f94c0793aa1622602c1291029300e1368242980327544c14a8d8b0a2a325ffc5a90cde140a461c76511852ff63b3869b8d6e1a6a5fdc5af12fe0a9a5fcc6d912f210aa239c47314792fde39a85a90e09106620c83f507d52fd648183e897e7240c1f548e38be6238a5f8c8fb1056218a5f7c08d06e22fb66e383c31b9129566b18a391aae35ac52a4ae59b8e37240468ae50c7d2fae2f48a1497d320ac3264be79052141a5f0c82313312f7e6578a7d196129ee3458a7b0b6a2b46568866897bb0dec1b94bb592b2257c4e34ba7886a0f9a54cc35d15312aee16c828b06e500d647d8a9e804b009401a49718f5620da3abc75714291f3613082468b831f342e04477883e19f21d8c97108ee2e9c1d84a5d88ee2e9c52e483792e220da22ec477174e2aec22e45f5974e11dc2fa487592e221d22e5c9710b951eae5d384770f551d365d384770e9917665d384770bb1138e4b88477174e2aec27143b3974e0eca30ccba708ee1862422cba708ee2112263cba708ee131a255cba709550c2e5d3830a841f11dc107456788ee2e9c2b3484188ee2102005c4770016320c64b4383976a0e0a2e0cbb50b812f6e4b88d9697b311dc6404bd788ee31fa5eac9711b31023e047807310252f4e292850f138d238e47d88e2806b00d44074b5b8b6e2d6a5e6c42307cd247e3d3891e896711dc4b88ba71ac612ca5e5c0291931250649d837b12810a6e0a08a2c85330a6414d8648979300143014bc7997632143a44bc592f21b8c4b24bc3927611f22d9c21b149516862d985a08ef31de422f4bc1828218ea1ddc3bb0f712efe4bb891712c9053602483148173053405c8370918b1fec3a988c4977b020c02e8b0e976f16b41b94bb5947e3a2c29e8e8c8ef732a43bd4bb38cba28e426b82f1058a107418e4bb1828214f40ac4a7d8446087c1b8447798ea06dc63b447388ee29f42394baf84161f025d4c40117512eb657d8e348b9b25fc2e64aab8f4a1df63be87448d0b0fbc55583ec8d072f945f186850d0629325d5c42307d52ea621183ee974b2e9c5198bd1144a12aa5d1ca871475144e5d38a33179e19d42554487974e121c2894ba18e8235ba5cfc71710d52e76423884906dd2e6e1b6809b07452e6651e89771015086627f82190645121e243830b0cea2f42577ca3b07d60f9c47e835d0c1d20860428820959b28ec4cc8aef0ca91f2612e87c904892b262ae8b50882f105c50cc3f707d5265e1e188e714311f0e29d8ac88d7b0b1429d8acc89f7117c65c8ccc89ef13ec27b82448b9302041b843b1957617243e1899707621af46f0445f9576117a3a2cabb0e89125655d849490af2aec42b440b9576102a3d5cabb0f5512ce55d84b2943328641b84b978dda1ff439442b7856e20625cac26b04851b2651f82c50d9202c423d4b9394662c4e04e8b1285b70b6c164837280eb0eb403a83a2972314bc29e89cc971f28c447d85af0c892e36519804712dd2e2e51e812b091e11d25c4c7831b65280e65e877b0f1a280a591ca33008e039a578c08d0c7e000c33345098a1e14bc1ac81b50a1124ee578849f06e11d3e630874f18c51c2649d8b230e1118ce31a863314fd2b2e6bb8d7903fe1d1a26dc72f0e5a012426d83128e171c2c565870891d307b40fd88e8970f1f543ef8a4c8a0f141c51d4b85800a0dca5c1c75b11992c9e59386f2970301f406a4af594be28ca515ca3f1456135c468c0b109d9075e10481d68cbf181c32f450795ea141a414ca3b11a220a2515ca2b147d2dfe0d181b90da61a8c35b868096fb08341038a4a96f7050428c4b7989ae29d2532ca39063a299418c475d8eba1d7c1b74b779aee19746bc46d18d4e1e9c39886d0958f28e427280470625192e5188253146203ac379450b9462192c563850a9577336c12e8cd8878b2aec1e28a8918b10f161e28c6e951331846318c511512313a4b8cd8f06ba3632273c4e7147d1a0645189708cf719ec340837296eb0cbc51c4b73922e28f25b8c1c50b7a1fea5b7ca3104a61fda5b6c3f316d7100c1fb8a4a96d318bc318836e96cf28e4023842306252d962f4880295bf04f41dc496392da2b7c4b14b638ac2059c12643f99466107c1fc4b61947e0edc27282c516bf2ae423e45db8bb6091a5aec99b04892d6e51a83890c75230e50887fb0c52230a5acc6290fa52d5e5948b559b9e37443c18db310710bfe17f831e96a7094c122442b8e621aa4384404b88560faa024c04b009228ca414c82913312d360d78b4c8b7316e41894b5184a609125a7ca871035192e51885ef0cda192a5a6c2790c712d2e657821f19612a5e2ce8a86926b277c5a3485592f224d2425c855109632bc6588ca7152e32625a4c011002e10d415f841d07452d1e4e38aeb139d2d16317863107e12af6094812291270d5c54c48919aee21ec6bc477f946610d420f81310efd13c62788892896b13c4448445f88be12d255dc3c518e1224e55d889294d32aec71344d38b92372c6f044c98992265c2698d5e8fdf13246ad4741899235622e4c5c91579) (ReplayFast.packedGroup 6 0x1f745ac4921947a261c35189210a8d2ba63b28b3c9413059c2b084be833b06741b843b5807e0c5a159c3b506e5042e47c82b2820b04140858370900f1d6c59f4411965230e46e742b39412276c40340c3946223ec0a980c305661042235c37109fe00fc18f4469947e38bc2c3846a832711a427640b782d633f2058c0b1016e064a10ec221043a0dc2364ca3f0a5e1b22078c0f1087521ee43d8a4c882716a4281822f14fd0e663cc879b15d10e5e03e80d285670acc209439187320e5c18941358e4631741c88bd6824b049409a831e99f328fc09b848f02b108261048cf899fb058c1b64cfb8b5e25fc5ce886299f304ac31e4cf785e215646254cc786ba26e265cccb9092921a63db8b8514f91bde3d486f68d671d04663469f8d661a7c340462d946218b44344ced890e33b266acdbb1aae3352342c60b0f3910561fb84150d0933d64cd8b62974b28c45dd8ba499e7361443a4c23977228c45198bcf184619d4678c77d0f1a1d12677c7450e9a1e343be47cf84e61f3a676c72318b933ae61e80070b7533a6415886299cf20ac4364ce585da1862671cacb06f62dda670c3f71251333e03b8cce99bf1c7c185848717a21ac45dd4cd9880227aa283ccd90a0d337621a8afe99b72b2c4ff85ba990328e46b187ad19011b165ce86c48117022c1b64cd9904a26624b6c96d0b161bbc1f84cd793362d4a66acd6b186d334e582800317bd304628e8c10879f17fc3d0438387060f3a668c09301c9190632086fc86131de43c6428d851a0c2430745f583c217d2667caff114933366e784ee87a30f443464ccb8fde35ba641cc8316ed2b4e56987a0995b17bc656461f97ca187c5f14cb78cba2182659cd631472355c6598d6b1a9a1eb462a415782aa055a25bccb71465116622c84b6954717a4326473d954630a239dc73b0e7a2932434ca3111f616944344cc986161c7a663cd6f198736145ec4c9b9936369a087cbe5021e2f8a660cd4d19652d5e41d8b56997f034c066808511b532de04c80e4978f32146468725178d32d66e08dd299671d2c5ed8d630f491d1664285d90efa2f2c3a242198432085c1914bd583f2072c28345b3995e32c439085b28b8b10742e24b7f8b6a1ca20e1ca93038528560dd819f14292d3e0d781c9169d230e3ee88c2959306d45644abd83921d9c5bf4857888606c455e44c990ae1322205c40b0991216e42b885a894b102c42d43838706129222cc38308b121d65ea887498db2f546d64bd997aa36aa1e2c3c517b11256669849497af31b45eb4c8b8a7a28fa576caed14612d265a48a3e951b28445464c7b991628ea5f4cbe914752ffe5ff8a30983f307c51d48e983fa23a2284c43f0a112e5e5cb8a34969b067c5a6481b835e206a3abc5e70ead238e4718a3a8f9306dc3e445318da614c22a2c545147d275e44589d688ab0b1c22a44518092114260dcc1b147502e604380b8982f28cc5618c171495309623c8b9d12cd2b9e51980ed15cd19ee5f28be30cf60432576c22504362b0c63d4ad1825a19220c7ca310c8623a40c748458c162bb215ac2b51031022e0458c248e8b21143a244a7894e38f23a9c7f90ea61f4a53dccb90ef117d651981ed14f5117e2fa845e91631efc1b94869916228c2324ca3d12ee20ac324485f90d22bcc430485990be21642c5465394661a2c5688652995b23544174cab841e1c92652c2e10cfd328650389db139d03ce07980e697b7360c5ed4c9f85c226e21f9c55d07e532763338158993735546404c978f1a32e20abc1571495317e14a88b292f731cc5a343ad98be0eb2480c0850df91fae503897b0fd6240264ac087074903f65f280fd17c517ee5f28be30bf60432645c5f111da1bf25b2cb6506dd32265088b38990f15942ae89c713c9165617a8594838710740e185c499070df4565467b800a19ea3d5c68d0f55305660a8a32986329a471a43f3883a0b841f94b498a7628e458a80e19466027420f853b14720b145a48b9b00860bcc61880e08a1315742844c819ad6315263fc2631336093263ec2f5137228e263dcab514952f1e5e380291971311e20f8c4698f3371c6e48c77877e0f1c525410982122c4263ac6b118e7248c2bd8beb07e131c61f88c6f87121f42635ccd1092922be0d8899b086a22ba634c5650ee3107c21a877098cf0ac42bb45958b2a1712632ce3d127638fa4cbc3c9132d317e03a805f161d31766358bd6973710d45cd4935922e24d262dc09307920e9262bc41507ee0fb262acd8117b51d7e4f2875f138d314e03e81ce94930b8452445fb86fa19ea2f0c5fb0bc1313638f820e98970d644dc4c499b4e36ea16ec32105b9311e04c83a2894f129c71f4c45883e1dc2621c20f191d31061078748987b35dc6bc889110ee2932555cdc71b9202344cb4837955620da61dcd571ad5265e4768996987336ec61bcd8117b6369a61acd77065e35e252aca5517b52fa64ef8be8986720ac5cc4c3186362ef41d24c2f97be00145824bc7991e2f1a616c0050d192f1e64c8aa319462f1a615c4fb1aa930a6666845e984f083c6478ca2984b01cc4094abf875a01d455f4c23977228c45198bcf0cea1d32610c51d14950136024804c8c330afc40c44a98c321d12253c4a709520dc260fc82b13be0a3260ec7310d521c1a60dcda91b762d546ce49e7851e040c4f34c198c5e)))) (q (q (q (ReplayFast.packedGroup 6 0x223e3548943126d1b9e1b785b70dcd214e1e28c3f07951f7e20087de90a321444128853111d0c26184820e8a0f28ec47d85068acf093c63f44c7898e159a57cc011166107fe0ff8a3895a7003466e470383921c0a405c80b147922be17888ae86430c8451c422f845e28f24eeccad147526260fd8bd485bf273457c89c6853f0b7c14f486995a61e7a2a9c1c50aa5042e4c4810a8f771eec43447eb93ba1faa626c01d003206725aac023003e0672533c53b07491b3636c86cc881f25fc36c858a823f245c608402d823e00b42074057863a015c18943f9946602741fc421184220dca277cb5509dd19ce273896a8ce313fc2efca390636299c18e434f938a271c3398671069e177a46cc25d0fba09221bfc8d9120a0dfa541ca3f09da2a0c240459992fe16bc2cc4b1188f20dbc5ce8b6911911c0e13c897f0e0504261788a3882072c4408481030ccd0b5651a86b70d361bec39642d385a60b5443347038d421c0a5e2c561178930ce5198423008e0b425e2c2f117992c2e1298cf4875328e4272804707522b1a406c9171789202e35689e110190a7e160829e886728e420e84328a972c2c2a5880a93c71b8c4f14c178396078432e4c1192ee1a625e5cc4f146a30fc3f08c4c91a3234423d43d199de0f443be44c1947e13041b84bc7947e0b1451540b5947a0dc415480b4977f28c401980ed01992e3e53b819c971b37445944b7386e213fc15d8a6496db0cac5be4aa5946603ac66843a9954a0c52035c08300d60ea2290c36d0a422cc65538b30940732346548a0296c70124219487390e6218259fc53b075d2c3621a87c280cf019c1f34a5f94720b1420e8ac70132269a34fc1a30d3d291620e82c500e925be6198a3c915f0bd45df48a3957e199c5b98b908acf121c4218c5918ba323c2b38c97041d109e36a842690f716bc4c3870c903725e44b242899466108c5c6428385060a2437e47df91fa0a323bcc41f086a0f9a184c5d90611196e5198bd1144a0eca202ca3111f618720d2c405148906766308c630fc228d40d2819c8aa7027c32d80de8a9b1d944e2453d836629ba281ca3f0cca1882134c54f0aae292a07cca330cce24a401d826901f2103222fc2530352297a107c4871086316462e871f041e2f1c64285d908be2f2c3bc44df8032006c00e876e89bb2e7440d836e898716b453f44af969619ea012c2f100490c9e4c38ce881871d1c15d8314804b28441938025095e249c0618b38895f12bc51f8327004a1f7c50884df11be130c01284af14222312261ca33008e09cc2148cb7100e14f467c8a33147e0b4420680ed0a02130633382bb09d912be2578a31064e00945088b3f15622ce225dca3111f616bc32144af947e0c9c01287df142212bc1938025142232dc5a28b38895f28cc59f8423100e14f467c86370a02171a12dc41d007e011421a8abe845f04ac24784708233277c45140ef825a1c1a05bc07701a50096371802501de02dc0128a3304e6108c3ef825b15ae08bc59140b78fbe046451887dd1466108c0238b8f0b5e23ec2f78503016e137c504422f81da011c26f8a3f087a0b1433383d9110213b418f85010a6a0cb456140b7930213141538705045e0dcc41280b6895b145c29f427d90ee21ea12dc4c30a9a096c60840258fbe28fc21e80ef1422009426f87fb0eca282437187d304ba09f401f8045115e2c340c38b6284fb107421940ef8fbe0464077416b8b5e1c12077cce501dd058e67b85b281df28fc19387651466108c02387df1422137c2578a3f064e1d9451984230fbe284401284df167e22ac0b180ef147e28cc21180470fbe137c26084c3095a105c1628881182e09f40b540ef897e11cc2a68553091e03bc2e344af94622ac44b785c70d7201ac29e8cf90c6e0b141b8805d063d05ae29a84dc82c728cc211804702d6058c25d84af08e61224246848f09161404206826904fa10d45b64ce5996e33f41ad8ce499fb15844fd4cf786562b82672c025163228fc20e8a11168a235c516813b06da011421948a39146271a3a3c3390e8d087e095821f039d04be18b812f0625227603e889c996f15846634cb38ff61d9459e4c4b880227aa58cc35719c90c861908b189873172c43c43278ab2312a10cc321064e086261ac2bb06420c7a3efc5610fbd2fe6105833116f92b866578cb10e422f7c10d833115c11f7e4dc8c4b147a0d74508893482171f7c0854b5983ba1d3c1b94219843a086258cc2b9063907fe62a8cb3186a07fc5ef877c911f180c38245d38e6a1c1a2e1c9e50ba511de47d888e88cb2fe45f340b7816e170a20ac2bb06e100961788024824b261c3568546823310f451f40c38ac22a62012ca3f19ee1d940128927087a28f44ef8a11138e158454c40258fea009205bc2a7196d00963718b3f08ca33dc5088935147a28fc16284df11020f645198047085204940618a33008e137c2148a3f058a0c7c0928501082a12dc58c811901260e6c05b8371145a009424140c394121584139847709862a6c44980c30819120e09d843488cb284467b8b3f09be24d451e846515362822232ccf714222cfc3b287fb167a28c449a8a3d083a28fc1628a11105a137c504856112fe11943f6848309da16740a088d719160c441f84b3f8ac22a6220aca33008e10744dc85010aa6153420a8b19182e024c19a8370967b) (ReplayFast.packedGroup 6 0x201e442880687a725e41e9491991f610ba486cd63147220344388c130e8123e617a8c1091e3269c02b48ef94aa369a46dc0ed007a03a245dc431147d22e61968b6c826b30fc09a44319472107421848b1911a2852437c99b00dd04d6437813506162f3c2438bb90796097445887dd0d8214cc553816100ee2b4a342c9f70d0922ce1398b0a916321bc09a830b179e0f2c4cd8a3f0d82325c1798a38914b10041708baa90ff107c1ab83e690df04d41858bcf079621bc1768a3890df1b042a88a3e903f27c460045519472108c2a8472b81d62e02360ca35189e1f843c74601940631aa16dc2db0d810abe4bb881f0c010a9615782a50e5521765538b9490ab069448e483396621d22417c05706e1209e55f84ec904328fc15d848d150520364378d631add1c7e243871e901720b441747bf86560c7a3dac0eb012603a23cdc8a507cd1e3e62c8c5c8f0b0f94122470984be09bc52547018ac210e2256c40319c106660cc8b7d09591bfe519841f16251b46394878f0e551b2e508854c885f16bc50742e385c610ba2eac7350ba91b0e6538cbc8d7f015c55f416b92fe05aa34dc0fd185d1a4635a86d08d17277c4ec46818e9e2f72338ca1110190c8620e83208c9f17cc32745918eca27322bec9790b2d0c4651e89df12dd07de645814103ee0c422bcc35906ba28ec50889348ad7209c345455194720b0456345298b6e14145f0836e8a231fec305829c8a1b00f418a43fd946a011c51a813b09ca0ff21daca3909fe13941da8a5a89ef149403d41d583aa07642928ad089bb2e744b244d5973a047a266ca391ac62b2c438445b88b611840e841d78256075a25ec5af0af1127e51c82e10ce111be3718b3c88af23ec294445591fe0dca217c4c51481049e0938ac0856b03dc0ee8c2d03390a8615082b4856f0a8415b440782522aba1b0c2c5147d0d7e36b869a86ab1df43c643518a762ab21a6cda7190631521a0ca3f099a1224541433d8cce24ec5cc430d8a5e143214ac021004628e417184ff0576135c53242878f3e0a1c3cb41c7825a154208bc75913c2245c1c381c7022e0a544ae8595138d0a56356838713c2245c32481c7108e212451c829513920c34340814119161a445b08a34861b17ac1c382f5022e236c2bb4295870e045c2ca41c7905627843568917126e0e1c23b8a3108ae0cf447e88f911e6071c19e88f311f223f44f0838708ee28c422b882b0d5a245c49b885d069a0a541328a39122e0e1c35689e1061a1ab43f18700861b29341a889d1139228442b2891d04a6243427b429590561ab449b834d10ba0c3447c8361052a1ab42f887850fc61f5c37e429586e624f438b87e30b21071e4888919038e27841c38a3108ae20ac3568917126e0d7c1648295059220ac1c389e10f7e0dcc187825310420b9a14aca4d12720dcc2f882950df9071e2d8882b0d5a094c08b846f05ce1e140e388210fb21f8c5a8883506aa293451a83410b9a12f42bb4361869a0c341af82c911621c5a19ec9e1070e11dc22b882b0d5a245c49b88f119d225d42ce830d067a0b241b985f118bd0cf641589e10d5a245c49b8387080e021451885b106c210bc19e87b4885f094c173436193c20d8441586ad122e24dc1868387080e17c41b9893d069a29342f58a3104a632fc237849f070e20ac4f086ad122e24dc1868373054a146426e81170fc610bc45c88bb13921e6c0da856b0e1110be4f089170d5a20ac49b830d06e60a9428c838709ba24f41a6837306fa1154419842f09aa21fc5de88ee893f1ed45184457922e28344e889f486c30e141b086ca880f0d34459878506aa0cf428843878d5a2784446835d1116339448b897904f2115c37f885512d226ec2b28a0d0afa1b0c4158937068228e420e840711e225d42ce830d0d020a941b985f10d7e127c1c387d68d870d7467284571116223448b88550aca327c51c45e3827615122bec457146211dc2be82e1147115f64458ce5111a245c22b88550aca0d741f3841d1471127e49b86c3061e15f222bc88b08ae21243ae445786ba115c2b28c7c88af0bd4445888d19ca09e44bc89170d5a27844b584e71472178c24f814106ba221420e8917198e294451f8c8b0f121e3c32482c50696115c23e45e39116223413c89170bc62e7224fc2f506ba2214672888b111a09e40a08979122e28e420e896b09ce278451f853b058a291450b847d00ae2ae4451849f1015339e4cd8b5099cb15841ae89fb14712b5651888df0fce17cc56a84ba864f169c1934cdd83da072c30185ad0e092ede5db89328c4717c43114cd185ea19fc51c4af980622be25eec1dd17ba0672527c1b5149d2e8e0428ba310052c963b28b248ad71b8c36c8395172a28d212bc2570ad5282648b8a0892671b643018932995b04dc1b84c1584da3052123c1c50ff2091a08cc88b023128264f082de807700ec073455585d22822216c42d0aa932a617885c4992f28e421482c5158d31fe51f843d0cf1296e52d837089f306dc27c4c4584a6266c12544f989f22712602c141027e1e5a5eac8fb0b5e261c6734bcb94220fc44f14b9b8a762e6a29fc6651809128e10684a30a7d00de01b836c886728fc162883e821304242194b31890e2f2a4b1c2c514cd08be51e8b8b153608ba4a1c4e709ae258a336c435188918a631485ef11f619b42d787dd0c9d)) (q (ReplayFast.packedGroup 6 0x8565eb8b28840708541018860879f1ea41e74cff96aa19ea598cb31147123a661f81dd11d133f6143837299ef1e946d34cf58f1a32e2678cc5510e9170e51d88850b8533b6371897f1422259a674ccf9098133966658b0a99c307743464cbf9aaa193a15acc43056a1c8a09fcc43195503ee51f853b027d03e6519866701f603e24f1c2f111ad237e55889e29113269c4dc464f95fe2222079c5af146623ec46f80f30c9d326e27d8c9a875328e4162842907510f3647d83cc997b009451a49d18d7215644e84a0599321d645024b0b998629645854cbb805213ea654cc8518d932062d68a2089873204660442b930e10ac30184c306e50e5e51880eb072d329e3c18c9f9b6636ea2e1c5c314750bbe51c84d705dd324e5cc8c851405115648c8454950335545404c5d92fe2fda327c7db0c9d2db60248b6c8c8728cc1398b22850b190c1428ada8d1328c434485ed0c85109e3ec842698b306941f54c35834a19323a5cd570e9530862728c5898371394023842318692f5e6d98c1a95972b2c51c4baf94720bc464b4b3f8d3a203259cca3f1547123c09c847c92c71f84474ccc9188123763dc86e6916b1a04620488996161a766b18d6a86330c6455483148bb72e745e545a59466108c5734583916a2d3a26dc2e506d9118e5c28bae888f28cc0218446875f169401a43419476223455140c984ba03242d4855e84872ecc48a41db88ae0dba0aeca3f058a135c178843d17f20574333841d00ad07060b78a28832731ac5d0415d812a28fc29d843d145a050409f82c509ae10cc51d841d02ba01fc4b183af086a158420e82f1146a01e40c982c500fe0ebc44480850db20dec1f588fd11d2180c26d87fe83271a74519415d947e14ec09f8a350db2107404a84d7087a10cc0ae8a3311ba2f14021843482bb06a420e82f1147628fc26b82c5087a22045fc853b145a0d040ae841d147e0bc429d813f146a2d8c51d837b087a28b40a082c517f2135c50887fd14d618ec4a789550ac2064c2c183eb11262a6454e860311fa2ce4171842f038105762b0858311262a740ae8561153a176c1f584bf04860324231846703b62b540e9415d8bb60fac1218a3102ba286438441c190d628c20c9c561012a28fc21e853b06b2070459f8463032601fc25f8583153902de5188253016d154651c8017002a269c2a840ed8a2e308201dca3301da00ea4b9cbbb1946121c646439b873628fa46bc2f513c50e6e1ab835b07362a9c13984e5058a011c21485bd07ca0c4a1cdc4e5058a28ec1ac835d008e10a45eb82730736284449a439b947a235c4b98bd706ba235c51d835d06b60d5c49383b707360a24639837510ae0db24b9c92714620f642408b61091a0e6c4b948d79422235c5b04bd786b6011c36e4487890e31745eb8a890e3d32461398242991f1df40ce8c4098db32ac27d8a5d18bf00a42fb4c59946a011c139818a985b28cc5e78675076530a661f830a982b30fc3a4432194720b841904bf9947e135c5414b6d808e18ea2b6c0490ad90bbe162842905dd0cd65b6833504152f76635890c96db2db45fc46638fae180a177ca3905de198c1b64a9b8e3e3102222c047088917de64c8c4085bb292c5be85f685530aa416e447588ea2a6c238413f827e28fa01ac03514750c2e1858c5d17ae2a246644bd997c21b025d1cc3f0fc233b2300c8410c01102e49e89bd10962e642054b0b9b0e2f6243acd8718d920366c388748fdf1fbc4064aff8fde35c23a0c74110192a063a08d70892b32ec24a4a5d997630a2429c8531921296e4298c928017214c00543c5878a32424dec3c5192524f61e2800a8e4b2974392474994ba1d22391ca5d191d121e24387229087121c421430b86161c8a386c1f90e1923e63ae89bc833319ac585417582ea06620eac7c103a91dae0cf8ba28dcf296c51c46dd950228e4218813b134d07062ae81c08da71b743b5453f802614fa263cb690dcd0c2626383088d3f1d9c34f4413882628c22bec6d31279112617888f8880f06d45ee4127889205b409341ab8356101a251c9170af910b613b842c8377145c25141198376046257ccc1514650b961728af889630bd42584ad386b62bfa454c88d15a51d8e3028763115113e649384f88e0706e4381470d8c061a9c3864c11950e321a592ca11168a2c92600ca3905c210c2300c84b0c012a7e1ae8cd891631ac44588a9e97d72d145c1440b98d6102a300c601081519f6174867c97c30c2c421413f827e2d825cccc990f1a1b0a4e1c8c3177526f61f88b988ab3156451c45d98bb233c22acc9c3137a2234445855d1952171417a8a528963139c258858a83830d640e0453786b215644fd406f8eee01ba24cc537093121ae010801904a6082c03e81a90f810c361ac830c90332604262886a8327064c40c4915973a24525eec1b7143d0aae155828c97b728e4196831c811710d404540e39466027421480e30106258a5ccc36f0d420d7a3d2cbdb1ac61e925cac4e109312e063be8b3d989a1d3c6174b3189ca10c2589c7ff0d6e147a585c96505ea10c2569c76917d52b4651a82730b792b0651f8139091e0ee23b5c76b0ffa2cf2557c56116a1285651f8b3b1459283e4fb857b138925d64fb86b88ac711642b1838292d3139c0248430927b1adc28d493985ea0fba49bcdc711ca372233fc2f10cfd) (ReplayFast.packedGroup 6 0x218e33a84b28ebb24f4271c89909c51c6e4bc86d912d51b76717889a8d4f161c51f469b990a1df434d85d88bbb210c360454793ee151a2b1c9a7083a0fba2a3c885139513ce4bf8279033112665198273186511a62d88bf087cb38bc51f8a3d1c3a161c57d410f821e249c1f28a3d0d5a27b451d43e5949e28ec4f2810f147e10f451c83e5124e1d645a389d1111a222c6458b610282294c28c8b9c884310842ab849887cb28ec51c803b0aca28fc08782c51492107408b8a3d0a7a110c2728665134e2cda130c1171475043e0878a3d04c20e1c51d426184c2043c51e8a4f122e27845a34261821e28f401d8565147627cc08b4195922e206a0c0ce211c8a11a42ee84f30b82158a087c75d0ac239342a785570aca293c51d8a390fea2c746d98759147e13941ec82c51102161c717841d118a045c70e89e51a9a043c17a83e5030209840ca8a4f118a25fc51d8a390fea1d643ae8d4d022e387420e8a3f1c5e161c27282c511020f6458e8db30aca155c2a785611c9a043c17a8c87124a06041f282ed05e6279454385a710ae01c44888747062a00fc4518186832b282c1db863709da01d40c2837112520cc418a410f9bb6358c01d8cc5187e0f2c64c878d10821294527875909ca0b1402b8c9717de2f3c6ce830b137a2e6463587411742172c43c85d7112a11b41c185c10e4e39145d68b35128e330c65f8b1f1a022f5c671873d021e247c353872302262eea0c0c03b0eba15842a78557149e28ec51c87f5163a1d6451f84e507b20b1420e89e5118a25fc0c08c87124a065420e897f06ba2a1c1ba85a7188a2c64176882d07de229c43141959416260c1db863709da06544fa81410276151c12d84910206103c2e786910dba0c544c583cf176e0d6c32e81ed0e360d2a0caca3f09ca0b1420e83b709da04ec12d86dd062a06541ad83ac990f15942b08c87193e25923aec03b147228ec0c0875d0eb228fc16289e50b7a09d429e8857134e15dc66384ad1416188268dc2f30869327e37286df150d2e467268a6896471f9c0b54a098eb21e3464c8d4d191a1cf46aa8cbf110631043be8cc11b4e32d459a84f1112a11b41c185c10e4e39145d68c311c3a2cac5048c9e918b100451d89e51472107417282e10eb20fbc51f835d086a282c462407193360db421a807093e710042bb82b114dd00264f98008952f23bc61047cd92fe2e7434c475d84a21f3233ccd550d761cec5e1454794661404591418182ca058421a854705ea21244238c7d0eba28e42b28a3f058a2cc451d818113ca282c5c88925150d151e4bf854712fe05a40b3858b09ce05840b284351472107466c8d1b0aca08ec51f83d9144e0b1449287591476279454b837700e20fc42d389110e8e0c5401f817f0cf12a5e51f82c5083a05840b28435154e269c58c8b3107de20b40c088fd152e282a68dc03b02c2059421a8a39137214f44d34547947a1ab448b8547147534662e08382949f00ec527444584e6111256ec429013a236a379c0d10de62b7268bc4e70a89109621283729a2b30fc2434d139c9a1c9a0c0c17f030211ea688cd9d186d10fe493843f14e1306e4418cb5096a306a271c46d09c5343e4418cb5178534366dd8d01186d341e61f830a94d3226c5344ce98b821162610c84f1b76175c4258c1b912a2cd42368bad09c70e0c72284e29787175c59a8afb912a2eb4534c46d1c8a1164271c7270b810ec62718dd10761134e6e784d2913329a444c493d94d238da45ccafb1131221e6e08dd4909f36fc443484b9b7e3752420c93d109d200e420884e8f6324f4425400b8016212a3b5c841109511b673b846c8bbb39dc2ee45c19cee1702386c08510051a7e0d2856507d90af615e8a3e8c2f322c5e1418d83fa1c320bac18d02e906e60dc876a856b0c2c15a433591720cd21b5cc211469032648180c886cf0b8460d435f86d60d9c43b87b10c2e19720e4c1b903920d7a171c43d05c5045e4bc81168a7f003c29f42f783921a7a0e0c2f7038111d623a8a3c8e4b1c8c39241ab888606aa08cc1af02310b9600682e499cb339451c4723890e1c8a262c43d09b213125dec91917752dee39c8704965328fc2728ce8926f172c44148d79b4e176452a4327834a1004193487f8b620e5a17cc2f910fd03ce0798a3a807700ec51d4555905a11c2222c429008e1ed204cc099088900ee01d8025147113162628554857b0dc415e8826918b04ec1db48b5916a1df2450c1dd0e9e2ca239dcdb311421a746df46bb9b66221c6df8d9d197d1a7634e88748c631aec49b873b0e7d178e6e38dc9170a34044cb40f386b20d7445540df947e110c2f1403b94721d6c51d89e50076230c519804704e62ef4079403b947627943ad8a111462341c51d89e5147e1b8c3ec875b142200ec4628b250c62235c5c88d09083a0f9c5b08b7b182100ee5188a3f09ca1b8c5088a33008e10a413980df0126026401d866712fe066449386dd0a89341e51e8979122e0e1c08b83f3138d2ef65088a3f0dc6230c51980471a0e28f41cd841d058a139455888d713a22e442e3831f143a2d8409b8bbc806f269c01b47538dda1d4a685c9a7056e0db2684c35906ba2d1a600ca3909ca3002683c979122e0662682ccb10f6e32ba681c02300422b2a680c1cb03c22dda5ebc1fb03fa2dda5c2c01900362b2a594cb850339))) (q (q (ReplayFast.packedGroup 6 0x1a5c3fc861d05ea21245ce8ab1149e0fbc63886b70d7229d44c685fd13e22994428827d0602217a283cbb90e3e358c5e88a33190a31b41e88ccb16162a5a121c5610051076e44f8c2082a3332c5858a550db904c63588b9d03b500a60148a3d0a1228fa014c2431476054451e8029147e141c51a8a3111521ffc51c82f1083a2d8c098858102ba231c2c4893c848700a451f8a35147205446d98ddb146219d46ce8bb9108632141e285dd14061ec43f08c4f147a30fc38f8c8d1956231426485071a9a1d042e58587147638744618131198a2f3c717815d18da1d1464c8d550d76330457f85d71b4e1cec44a8dbb166a2eb40c08b2b042a25ac4314151947600a45198a3d147e141c098ca39146a19fc5e2842305e210f426b82c50222224c1ad84cf0d1e0c74177899b02a20de4098853f0282198451885af11f61f743fc84050b3217f412146618b7a091413b88810ea9141e51c8a3d005228fc259c2e305e2107408883e688ff32145dc8a31181a12cc5eb837d16961eaa0e9c423058a2c320e3c35d110a1af2035c1d30f8209740e34029947628d403580290a0e28cc2c48a31147228cc35888a906de207449e82c7173a23ec3ff897f0b5e103c67d886d09ce0b84194866108fe16022c4c7671625141e51f8a3d0a12141a259cc85181a340c5c28acb17be12ca283ca3b1b3a28c451a8bb9190a00a464c877f0bba3234651806b13ee221458f8cc514ba210c1e28a03092a358c6658a391c9a28fc3c187b109921fbc52b85891a9a35546b581ff0d3a38bc283461f8db21f94399816a8b13358c2118ddb194a0b8420c84df07fe3674672861f1b4e29543be8caf19621c8453b8b4b0b11187e51e85871c3a38bc687458984362372282ca1111be1a5a1bfccc31616340c5c28bdf09f50a9e0e28b6c805306a451e80290a1e0c3451f418f998a32cc5e84029947628f451f85871bb628d4518806b13ee393470e8a39190a2ee42ee8c8d10860f145018c4f0f06221454d8a3111f601ac4428a35035227dc13686d912fe16bc46c8bf7054e1c1401486b10abe31cc2f78ca106e60dfc0c7898d0b12275457d418f8db222143e88a0d180e2bea014ca35147201ac5188a3d1c5e2ee44218c85078a17744fb8885163e331430080291406313c61f871f191a1f846558cb9121a13ec6b18ccb14ae09b40d488d90b5e1b644bf87050e6e2fdc1538a3f0b0e376c7268e1d17a2187c2828925146223ec4428b9d0bd2063c37f4505881e2634282461f946a28e40358a31147a38bc5dc8843190a0f142ee89f7110a2c7c66286010052280c6278c3f0e3e32343f08cab1972243427d8d631996295c13681a911b216bc36c897f0e0a1cdc5fb82a7147e161c6ed8e4d1c3a328430f898d11ad187e51c8bb9108632141e285dd198a180451a80291406313c38f8c8d0fc232ac65c890d09f6358c6658a570db222143c18ddb1c9a28c43e88a0d15f627546ce861f19ca17644778d0e953728cc5e78a9b0cea1ac46b18c730d9633143008c6b121a1f846368ccb14ae30fc2ec8d5714aa1a747178d0f1b4e3672282c885146214144ed88d79ac622143c18bb9146236742828ce513aa343c30f88d6963f284434b8ab10d951dfe627877f14692bee2d7897f0db209b446c8cdd054e1412431cbb9146228cc5e788628cf3220c59585d70cf112ce07b84b295372ee46168a3093a326144b48b088edf25ac51d46d3990a02345f6896b191d01ae6428bb90bba32343698cc500d63264651876f106629723b7ca3500d6326451f8bb9108632141e285dd0da633143008a0318d624346b18a39189e332c52b87e1187e1c7c62089d114aa07fc3be8c231ad632bc658872114ee2d2c6aa821b1a9a0b843b78419194a0c841ff87b893a328f42848ddb1b6638746ce8ce51b4e213c2eb8afa80d71b4c6628c85177217746468c4f146a1f8454d8a35177228e47268a3100d619d43698a3f0db21f840d48a3d0a12210c64283c50bba33143008a0318d624346ed8d631b6638746278ccb14ae30fc4e885d9179e09b446c8a3b1b3a339442785d718ba2fec31f8947166a0f9257dce4d1b76221c59a83e4953731b461f871e94af33cc59f87ad14ad1b4e518806b146a176e3fe8a1108de1db436986b10bb529864548c0880d732145dc85dd10860f145018a61198a1804635890d00d6172c6ce406b946a29840358a3f0fc228f42848c991772321442183c50bba280c6628c6b14662f446468c4f187e1c7c63689d107a332145dc871f18820f44518406b947201ac51e4a61946628e451a8a310dda284451f86970c562ac44f18bcd149f0b143e6897f06f22de4347843480d728cc1fc826d088e28fc29d806b01c6110c4f9c13d1939274670e8db31ac6332c6ab8a550d3a213c39d84b51bb62cd472683e492d734145a58ae4927b1ac44eb836e918b32e462f8494914f10d41d148a39b52306a3bfcc3f0fc22a6a3aecdb30e76213c5e1471b85860db236ecda71835081648b871a826305b40d5406b946609b40d4853b083e2e4c1fc809d086a01ac098820b040a04e43bf46799c421d72283ca3d0b0e376c70e8da70cf21e0c68743f9946609b41fc45058a0a141a34dce21127a1b74236845914c2170233ccddb147a161c70e85090cf10f461e881ed0d35060651e8e1d0b0e060244cc3f1141d) (ReplayFast.packedGroup 6 0x2d9a039c843190a0f1461f84871406323419a8cb9114203dc3924029805228e451f84e500e628f442b82e1058a107429f8435063a0c041f740c386de1d8435b886880e700a451c8073007e28ec51f84e514620b14598831905ea0ce4045c5af122501ce51e8a3f0052215c5188197118600a451f8a3d10ae022c0cb80c302ca10d451c841d0a120b1451885af147625fc22b816702d223ec27288a900e600a451f8a3d10ae0f440cb40738566068c313884905ae18e42d085b9122a142c513850500920dcc17689a7124e097418c837d133622041998b1b0e8e20d413480731329022e5188297118600a4061816902ca059c7268297198a0afc51e8a31147616bc4bf8457147e215c47d88a909e6157411d81db0346189c42482d70b3a18e42d089150a16289c416804906e6249c1be8e2f147600a451c8a3f09ca28f42c38e1d058a2c6407d831908fe022c3a344f3805228f451d8a3f10ae17a215fc029147a28ec51f88570aca17a214bc029147a28fc42b8197947228cc52f8288818700a414b8a3b147e28c42d7897f0fba115c20288c3147213945198499008e108c139819701860dc415f8910856728e416288a909ca15ec1f88a6114a6322c50e82f516c201d418e8137161d0a5e51886610cea17f45dc8843190a07246a68cc5094a00a451c8a3d147628fc2c38d631c3a0f1461f8487191a280c635890d174213cc6628029147228f451d86610bfa28fc2c38e1d052e15742b08e4d1c5e183407d847e852f28c401485af147625fc22b86610bfa23ec2de81c504d622a44fb860b04f20a5c12e856f048a076c0db862710920b5c14e850b056513ce28486790ac2393471780fb193222a4651869d146216bc4bf84571472011c2a884f30a3e0fc234ecbcf09561d246aa8a5703fe1aec39d84b5112a11b41c185c10e4e39145d68ddb166919e629f8a39083a14241628a310b5e25fc22b84e50b7a22a413c86790c4e212446485050b7209741768b5c8cf328e42bd83f10d72322c5b08185021213ca23fca391772210c64281c91a9a12941e28c3f090e280c635890d1ac62e845188675179e12ac52b8d550e4a376c3c185af12fe115c47d8c9903b61d2431386b110920b5c0ff850b18a22d6434e847e8c1b28c42d7897f08ae15440ed851f946216bc4bf845706ea21244cd850504ba14ca14bca310b5e25fc22b88a904f223ec282855f0a4621245ce860d052e147a2f4ca310b5e25fc22b8a3909ca14fc2f782f505da14144cd85e88cc300a451c8a3d147e215c5198a5f051117f6014832314660f4651e8a3f0052215c29f843514721074518897f147616bc22b856507ce0bd4176850513360f4207fcce501fd14fe51c84e5008a0bcc218436b96e628e2168c9a7025d065e139804709ca04dc1b581970dae2dea061ca3905a2030c1b844ab990a30fc2438c8d0e4a12ac29f45ef947210741f38435008a0e422f4c25d106916663b784fa8a7f13ec53b8c8518da13ec298c9e9114111fe23f88a28a0f212452944bd897a28c20eecd4d1ac628e423f8c4d16aa07743a78c2f19c620da23fcbcf1ac628e4611847e88af211c22b4505946223ec2d7855f0bd217bc13c83f883ff358c52e821303fd11561cd8bcc881336ec5c28c3687f325fc5fd845487a3097453943bb995e32c43c08b050f7a102219acc8519562312191c565142501a652380e500da01a40e742bf85ea04ba154c2bf16cd09f64d38892813328cc139809884870b146578cb10e4229dc5a58bdf0436199c37383bb055107261e287b082a3012439740e389ce2d7c50b406b88fa2ae423d40299476090c51e8029147e038c2b281510aae153c2ae8a39083a0b1451888fb146a1b644bf86110b5e06a435887ff0af622a453083f106de1e4c529866b033214c40e482f5063a012419a872f0df6157c04285ef0f8201ac32e8851049e145c191886083b72214454889882a300a45188a350486038c2ae8bb9108632141e285dd0bb633143008a0318d624342b2897f1c5e1b643088d63191a326465187ff0d62393451e8a3f0b0e387451c877f14ba332c52b8151146228d412180e300521ac436c856512fe18442c4836f115228ea0a8cdb3058a107451d88a907e20dbc2798ddb14a619ac35b804905ea015c3978735185e1df46ab8a550d3a076a080c4e7090a1a3c33240ff9aaa251c6b58b3518aa312433c40fd89ce2992071ca33147e28f451c815104da038c0a88ddb187e367451d8783147228cc51f81c71772210c64283c50bba280c3d88a350fc23234627871f195623142648029048624342e58a310a9e157436c85651c5e25fc3088d6317a2393451e85871c3a27dc58f8cc518da332c5858c1b1b4e29543a28be517c603dc07e810101fe199c162853b04fa249c5418b150f7206ec1b840e38d7a038c16283f90a76111c21a86670783110c56f41bb878206ea13ec6991092283a0a8cbb9108632141e285dd14061ec451a87e1191a313c61f871f195623142648029048624346ce85cb147228cc5188a3b0846157436c85651c5e25fc308861f11f616bc7268a3d147e161c70e8c991bb609f45dc8843190a0f142ee8a030f6228d43f08c8d189e1c7c65588c5099224342e58d6317a228cc51c8a310f0622144fb8b1f198a31b41e8815084fb36cc1628507198a1f7408585050eca)) (q (ReplayFast.packedGroup 6 0x325c0ff8561147202740da8cc51bb6047c09141ff813a28d451f8a39036206cc4d3853f01f1047e04e8029147622144ef8406813b047c04e803b146a07fc5188a110fb61d4c55886ed0c561372108c75b142228c451d89e50be618b4403888505be1bf41f88ab1117e242208fc1ff061a00a448b809d142225dc2a88a310422047c4238585147622ac10a8a86842328e451a80290422011c0ff8977122e027450886e3033228fa108c30d013a1d940ff8029042228ca10ac6a30a5908465188917142214b42d787dd0ce2128c371846f0d4629fc2a48365173a0d2425e85ab04e20d3a0ffca3903fe0274014822d084608543fc82f114621f6c21385af0ac21b541f3855b14760d744f285f30c5a009420286fd05b212ec01a82930d6e084210ac09d042a28ea116c09d146228cc4614215804a28d20ffca390ac228c451d88fb130e16bc4158861013a1f7417881ff0a622a6460f8bb3147d07fe51c8a35013a009451d416b8e3205aa0e4ca3b13be1eca04ec09d061a07245188029147611fc44289df0ece287a0e4c1c9013a07760148a31147e077451a8abd08fd077664b82f508ee28ea0e4ca39039228c456782f1013a10740148a3f09ae0424162831d0092077451f81c905e2158404e8a33005214fc0ff885701f107fe51885051475077651a8abd03b907ee3378c170ba9077651987ff130e16bc15786d90d621b1c60e836f1436181432e86690ad621820e4c09d198a376c1868122826322a467d4123946228cc01489870b5e08b40988e2f1c9a2ee44218c85078a30fc2438a0318d62f3c518851303f635346aa8aff039212943a08b3f0d7628cc33a80290d4e03ec64c81ff0e762cd427881231476085447d882b115207740898c50826328d455e8131147508b62828a3a83b7340c15f4153966a13c4091cc3114d215942714113957a33ea07fc9df110a230430740f9883a2e9a05dcd091489027651c80bb146202743f386d9140231742f4409d947e02ec518841d058a03e429d87e70db2280462e8a3b0be6279456a8a33013a071c32040f98b720c340ed80bb198a35345dc8843146232643c68841094a30fc5d187e70fc21b644de8a0118ba2e64635874101fe28c43f380bb0db2148c096897f0b5e1c140ed8a3f124e1c54388812301f2065a07fcc4f0e3e310c39e8d5515fe2cfc0a98a331476353435d8a310b5e1f9c6d98a3f0b0e245c70e8afd0fd6376c2f988fb097618fc06f81130ac239346b180ff1b39044e3ac8db31bb618fc4f28a3111f617cc71789171c3a35346ce8cbf128e2f0c72682f112b21c0404589191576044a0a9cad5147503e63ac86b107e21d5c30289b10f2d037e3ac8a311aee35e44488b7710ee1a1c2bf8284817728e451a81db0b7228fc2728927083a0b141ec85391102153c2ab860d1466171c24c8099008e0e6c07c80df134e0fbc18f815300ba0dc4150832d154e292c05d853283b728e40ed8a31045a1f9c36c8a0118ba17a2116c22d0ac215940ed85b9146209ec38187e70b5e1b644bf87cd147e1f445bc85e7058a14ec0718b39027a15242af80e084f70c34518822d0ac21fac726856503b6376c2dc8cc51a9a2ee44218c990f1a1d6442084a5187e2e8c38187e70b5e1f8436c897f0afa26f45008a3f1c5e2c8c29187d10d32067c2f38b990b0e263438c8c1118d61cfc62785491b3e1d0438f86450b9609ec30a8a08845b28e451885af0fce08b40ed897f140228842f4422d83b608b451885af0fce28ec47d89e515aa28cc37f8c030d121bc41fc8703173a21441a0422d94762b545198cc51a9a2ee442181db174626f43d884a5173231ac3a08d9d0b9628c43f385f309760c344f287590fc216bc61f8db30bda38746ed87eb045a1b644bf8a011442313c591863f0e3e1cdc43c8c430bae1cf465f8947166a0f9472682f1178a1c04684881f0dfa283416745fd83e207cc1d1457d8afa1f320edca390bfa155c2a78a350b72107451f84e50c1a190c24c80f901be076a306cad5147517f651c8539946a17f4116ca310fce0e6c29c8c9108aa21540b4816117f6269c11680988bfb28cc56a8a3a8bdb045c51d45b9946228f448b83ae8b4328fc16284e508f90ebe51e89e11476238c2f988fb13da22343528b9d075e2d0a217ca310b5e1f6c47d862d0c3a16e2116c97f14621f9c47f842e822728c43f38a3b0be612ec08986fd045a0a4c56c442f946216bc3f3842f0b4117a651d88fb0b8516e62d7870312fe115c1b7430d94760c3451885f311f616e451e8509147d16e62ac8be8850b28c42f687a9050916861b985ed0abd1376381897f09b915be3538e1a806f00dc1b845518dea21244b241158f6e0452298c7310d521b5443d451f946a2a9c568450f94ee14c2186c30d005228c451d892108fd07765e78c3f190a2ee43a481dc83ff35346428c3f19321d242438c8d194607fa282c477124222a45ce44f3990a30fc64c874917021d12186c55d0a1e0c3451f447f947611dc41588fb13be0d045ce4131915204c21e8c2f114810cd602282fe866706dc0da897480cf019c51942bf970a08742dd42b3825206c440a429790ae284c0b2866c80cf0a24211806683f72ee425580f7190a2ee461f8487191a31b414b81fb11410a5e6428bb9187e121c6468a310956338463641db946602644d384e5058a) (ReplayFast.packedGroup 6 0x1da43b38183147d062e41187ff0db2283450389df110a28c4414899911aa093c0c583730b6a1ca42c089510b05062e3ff86d912f21aa458486eb03162c1a0fdca310b522ffc2da81fb11b203742a0418b8592150a0c1ca310ffe17d404e82e113a220a4294865281ff019c04c856501fe28fa08dc6d912f202741708a31084609cc5f988d919ba119207fc09d05c22cc410a81830b79019e51a8099013a03fc01d8a35013228fc272809d05c2159403388570bdd019e01d8a3b146a28c44ef89f7110a260c3b381b700ce1b1c411899911a6233c46a809914e609744bc8afd141a281c2a585a90c361c144ae88bd169d03fe0c58a3280cf00ec51d888513be28fc4fb89830132159407f8a3509ca06dc04e82e1146228cc0338bcd084609cc1b387cf0a3e2fcc24c811b11b211ac209837d17cd03fe518803b1476277c4fb888513061d9c3b48a35013a0b8451f8b3100922e744ef8885169a0dbc4118b4f117a266207ec6b50ae5026604c8a3b005200ec5188885165a23ec41580fe813328ec58e803b813a08cc51c82e1147200ec51f822d00521d641628a310fce026436c8a3b13ca17cc12a8a3914621f9c2f9809d06ba223444589eb11f2240c2d186450402103c18080fc84ab207c4c189f50fd62c8c37e84bb0e6e0b3a119c22d005228ec56a8a32845b026401d8a3b147e02745188a39058a0b84119856517ea28e451889df10560d041164233813a28ec04c803b046628e451f82e1058a25e436c841f122e277c40d866b1a1229941808938849f1ccc39b8662847722343af4233947228ec04c8a33146222a401d8a3f058a08b655e8b9d083a0274170891714621b34273831d06522f5210ac18918010636162841d1735026651c8a3f09ae0b1404e82e90ac228ec04c8439083e2994347818d013228fc26b809d05d20b1434782951462158451d8bf50872107c2f989e50eb2205c5058c5b0d2a28ac2278770831b00a449a8c690cfa113c0b682fd1481026651c803b013228c45198a3f1476230c0148abd0ffe22a436c8979013a0ba42b0891713be12cc20e8b63031a08542278bf5153203e449a8375140e28344a9836f159a1ca42c788230e6a1cdc3eb854a842b02741748561042a05b40b780f8842b0274174841d147e135c162831d0ac2290417e8576831b28fc084856102ce06242de409994662b5451d403b946a28fc01d83a9013900ee04c8a11146a026401d8029147628c45198765196622a408c86e0819314fc1b64099946a28fc04c83a90139026651c8a3f058a03242b28a35013200a404e82e1083a245c51d89df1a1227ac18085de819328e46628bb9108628d46288d15137a02646428a0318d618045e78a31146619d425587ef013a36742e58a3f083a060417084e5058a08547268ddb019238bc44988350aee0f9c127825507ea0d6c24b885d09e6355c57f864f031a386c42b836d066a148210aca39013a0ba42bb8a35013228c404e8a3f098a00a448b82e91476277c4818a99168e257c4ec8bd5183e2eca064ca39013a0ac451a8a3f058a139444980c8831b130c3ae40c9883a0ac40d981b1133601142bb82ff0a41026651a8a3f013a032451e80990aca0a5c5198ad51475032651d8099146a032451f418184ea14d45ca40c98eb228c42f98afd13c2159404e87e70d5a0e1c22589c90f4e1e2428c80c914621f9c3ac86ad0896278437b897915fa159451c809d05620b14272841d08aa28cc0c082c313362ccc02282ff0aed03260c58a3314e603241708a38819315dc5fa80c91575062e191816118d2059419141819462290c16d86c717fd054e48b8387116d026651c8759146a28fc27282c5013a026448b88b7070e28ea04cca3d14760b8420e82c315aa28cc04c8499008e09cc1b38aa7031611aa089ca110ea5027604e8a3881bf2cd4278869b0ade054a04ec09d03022a4c51d8113085e06042b28a3b0226279404e81b70a8e060404e82331476044c56a8a33147e037c0de821481bf060451885af1476044c56a809d046608ec2b0897f147e06346b187e71402288431f8117147a161c70e8ddb1c5e39346d98bb9108630fc24389bd0f62353466284a50aca0e142f984bb11f6324c635874101be2e8467988790bae225423683830b821c9c7228bad166a251c6618d9c831b28cc51a83fd14be0a220c0c181038602720c0c11314762b540c0809d037e06f4548844704fa268a0c0cd4d1772210c61f8487137a1ec4649885b1476044c4f28a3115aa2f4451987e70be612ec2d7809d036e10bc3f58b1d0302045c4bf8ddb198a36cc70e8c6b0e820634519845505e60bb44cd418d946a313c30f86d9031a288438f8b230c7e0ad439b8a3f1c5e1cf42c38d5515fe2cfc35d8d9d197e251c5e18e4d05e21c044c186fd067e15fa10ac44703a507fe211855283bb015c36482bc836b16bc3f3897f0db206320c0ca3d122e0eba091c181147d044e0898029013a06c411f81b30af2264c51c41138226077208fcd6b0b6630aa089c09d036a044c2b0811f147233146ed8122822728fc51c809d036206cc4d381ff005228c40898a39159e10745e6821501f228ec1ae85410b5e0dd441589df183e0abc42f834107120dbc17b865c822728c456781ff005228cc51d882b1152044a10ac04301f107fe51f8a35013a06c40d98a39134e))))) (q (q (q (ReplayFast.packedGroup 6 0x43c51a897f19021e3451c8c4f187e0f2c36082f714b61f846ed8a491a9a28ec6ce8b1d0c7e045c6d98e1d03a632645cc885b006a2f441a08cb90e8230e42eb8113006a28cc0e98a391492107451d8117147a27943ac810f146a25fc6408a3f058a1b6417884d713f610f438084170fda22040888a0b176a133c216847b12fa0f944c88141123e0a0c12387a0822709ec6b18b3507ea13ec53d8cc507fa1f640898a11177618ac033857c806b074c51c8a49083a28ec08b8a3d021e28d44bf8c810c7e35346ed8759187e0f2c36087e1189e1ffc01a8a3b13ca28fc178843d042e1fb46638bb512f900d66b18035198a1f640898a1117d618bc2be40358ffe0bdc52d8b9910b6326470e8a3b163a36cc4f28d9d0eb21e346358741174230e42eb827b166a251c1fa8cc309f62ddc61385f1079e1c7c35b8bbb11521ac401a41d39472292420e8a3b022e28f44f28b1d0eb225fc51f810f146a1b640e98a3f0a760b1420e846c83a7260c0e9810f146a1ffc51c8a491476045c51e815d1ac6387458e8db312fe320431f89e51b3a35346ed8759189e30fc1e586c105ee1f8440f898308aa27d43ca878b198a12942098a0708ee31ac3a08ba11872175c13d8b35128e330c5eb889116ee30f421287330fc620443114413989e30fc1e586c105ee28d422a8cc5094a05746b18a3f0a762c746d989e512fe0b1471786d908d62d1c671892710e2104c38f8c751775074e3c8879314662be435e82bd03a62db41ad8665087111de52d81fb1992117c5e7446f944631ec42a83e488db0d7454c83a305e60bb4258809b0cca20fc0c6446b962a2ce4493867288cb25fc498427b9c5e28fc51e8e1d0b0e2eb45c840658b8209d4032827a88ab1d6c50888cd168a32221f2c3e5181502764fb87590c160272174c40105d2115222ec8550b8511562b081111159112e5df87f706d5109633b84248873139c219442f987232fc20cc5d7128e1062210c3f503c20ffa091cbad0245106659a8410882b050407144138b0e296c51a87e113ca07ec6358ba1198608cc2eb8297166a251c3ac8a0b06a9104651f8e2f0b0e0a5a09cc93b147e05645fc8139082910260998544842f1d6410b8372880f30fc4b14405946a1cd45bf426d84da2b721aaca350db2371c6e4835511da239c2428ac50c060ac21ffcdb31b3a28ec4a3884b08122aaa1feca3317a228943a643f9828231fa048ca3304da10a42808090854f0a9c51943f59b3a32fc10983ef9b3a28ec4a3884b1a1a18fa1f2c5ad0e6a24bc1b343d399920b621d7c7b915050ea658a84c0870f25fc6a68a35181a2f5c641887f12650e160a5882e842f0f3c10b890e813b07f40fc81e10ffe02721b4ca3f09ae1dca1b3c5ad0ba50d962d78864854f2a941538ad686bf28d43f9858c86ab12443488af0869f28fc47b869119161244276434986aa0aba1a0cbd9189e28d461f87e11992309a19fcb35066b32d46538886864b0ecc1924329979e30fc66488e906490a6e49484ec842f322c14d41db842e076a192cbcf1466310467f8c1486470e8426042fd9b3a0bf451d431f8da60c342084319986e0c366818bd7059222d2184cc3705921df2032c56f00c90c063be82ae85ff13ec59e82d885fb251c42586d319a9002e429800a85ef296c00542df9852296a16dc21305b304fc65d85f714b90b3e42b871a8593340c5c28bde85272cd44a3884b0da60a4a15fc94705690af61368446852b175c14a42b58bae2cd414b42b18c2628d2157c74b19ed08461088b8904850a5e5d688b904aa09d468c4295928e225459a8255175a09d467442938e9633dc6dd428994721344192831c813b247c1b986b50f4500a6014809d1472157417085c500510a1609f88c484fb0c242ec8d5708b9038e0718a3e811f0d6c0d9808e84df1384137842084f7391c68942759c8a344a138cd5715fd0956726846c849f33cc4274243901a213a119c5cb109d08b66798878842b203443c4211901a220a100c7230ef507ee621877a83171e9443a418998aa36a20c1c525125615520a8c1c5031205420baca110645046e0cd81748013241c00440ff863228e206fc36906bd02663dc831480cf1f6c558875280772adc5b2402980ce284404c80291476277c01d8067110a2ba204cc03b0422019e51c803b1476019c58e802880cf019c51d803b13be27dc44289830ed21d9c04c8a07013a0b842b28a3101fe28cc6528bcd1206037c44289df1052262430186d907a618cc35486550c9a0dcc411864706de1f943e48201160e044436740df998a2ee44218a3b00762c7464283c50132159444289df13ee260c0db806701fe28cc08d85dd140631ac518809d05c220a465289031312180c3008c8d189e36741ff841908462f345e886d90fc2376c3c187ad1c5e28fc61f83d30e3e1aa4654868d06e61fbc3a280030826172c6ab8a551ac61f2446c864f1b4e0444136826304ee220c65a8e4d1932125c06f8bc31656386c41d824312e103fe03386d91476277c01d89f7110a260c3b48767013a02642b28a310ffe03fc0c186270d8e208c0c58ca50cae240c61a8829130a262431a864706e5060e518803b1476277c4fb88851306019c36c81b7013a0b8404c8565147e060c2118bf31052142c30181fb17ce1aa41e9418381fe019c01d86d91476277c4fb88851306) (q (ReplayFast.packedGroup 6 0xa2c1748a35124e322c1b484ed09ce103a1a7ca3f091a245c51e428b85d228d44fb8bed1a0600140108023133e26c44d58927147e28e41628d63017636cc4fa89f1191610741a7814309fe052c1d28d4d06d205642768ac51476367404f81f509ce255c1af8ddb06a21ffc15885730e6e0a2c301434f85ea0ba451a89f717da340c4d58927147e28e41628d63017636cc0148c8b063a150427384d70092245c4ab8a3d1c3a376c2468ac51b3a18ec3fc87ff0f221e1c6628bd1193232c40338bd905be1b0c642860118d6246c438834e85171c5c1454351926a387451e8c9900522f445f08bd905be07f4649885b10e206f45d0806704590d3e27d8349999606f2174c927191618dc48b8a3c857f28e4162825b021108563a08214854b0f1450186c3171e1e3a14acba10379046648b88ab0232223452942159c3a28f4642891b05fe0852032cc31113609540328124852728fc5228cad0b410a161888a3a833f387451e8ba11b66067a11dc1a5047628ea141c40118cd09865588696831f32146278853187e0f2c51a87e10f1e280c635818f0459096651f84d9089e2b8a128cbcf1466321416c84fb0766093e68284ae8487321465c850f118908ee51e882b055508b66428be1078a2f645018c4f146a30fc3f08cc90509067e1098cf10486175c0cf8410842f2a1c455421583ce08cc2eb8293082107fe243891b00ce32120fec8410f621e3464283c483f701f407580ce83f30f7c2b841f3949235320eecdbb076102ee51c89af134226cc0148a3f1a1207cc4fb8537135e26844d98d09083a02ec51f82c519161b8c4f189b909ea25fc33981dc83e72b24284855d072a28f445789b8817726bc4d089b313ee28fc64580ba83df0b6467241e983d636ea0f3cd6319c9070e1168a59042906fe62784071469067e59a810e82a730e415f412588b215941c1410f842636cc210409584c623aa048ca35033e2d6a041ca3f058a14ec4108a831582024203fca3f0a762b044134067987e01fc64c810f146a1f840418bd1068200d42b2855d0ac228ec04a806707961b0452d8b9919ea0bdc264890d14661d640a98e1d03de36cc4bf8c81024a358c51f8d9d1bb6339411985d708222cd44a383ff1556084c26f8d4c812b08ec2be4083806a159451d855d00fe1d640a98e1d021e313c61f83cb0d82296c5cc8c9903de36cc51a897f190204942b086d90c22358c3f08a3903ce06fc662863f1bb6102c635890d0f1a279461f8d9d1872175c2088b35128e339427d8c270e3e2eec38188fb0be622c203fca3b03de049401a855d0ac2043c51a8a39147e0b142b2853b03d2249c0e180350aba043c51a85650ac228e451f82c5024a28ec29d81e9124a249c4f281ef12fe320420e85570a9e0064522809507be0d741d2808300fe265c1de86fd0be617ac0678b9d12da09444948484838707cc0878a35006a15842ae86d90aca25fc30881e7198a28e451f82c5024a28ec29d81e9122e38744938d9d08d627940f78db3189e30fc1e586c105ee296c6b187e1083a2b2c3ac83550ffe376c0e18cc90e3e2f3c5dd81c703a5070e0fd8c6b0992243461c85d708222cd44a38cc31742353417084ff03860c742a0879309ce15b20f9cb490b4a27ca0f4c6d903d21f4420a851a824b28f448b8125147507be01a855d14762c720f5cc3b055e304c61b41e984761f320f3c97f17d62e0c3ec8b690d42146c385870f0b2d074e358897a80cf1e3401a8565021e313c51a84fb14f6331403383fc838700d42ae89e5153e260a033c067177506f661c8cc3083106d62e88a3a83130d6c20e8435134e28a44cb8aee824726fc0898a4a822f247468d8576822728fc26884890a89027661c8294806b00d451c81c3013900d60898a39021e28d401a873108ca169c34886b503fa078436c8759013a045c51f81bd037e074c0f481d31c3a00d4682810f146a109c6628c3f189e06d45dd871f07961b043f086d90e621ad451c8113013a045c51f81bd1932309c27d8a5b03f631ac0df8a33144a2f44677827107fa0bdc26487ef0d22124420e8db30eb2119412c87a706fa07141238ad7159607ac01a837d021e28d436c8a390226045c39886b5013a28fc0de81bf083a071456b8acb1002074c70e8d05084e331461f8c4f036a2eec38f83cb0d821f8464c8c2709f6296c0fd8c6b146628945e88cef04e20bdc26487ef1c5e36cc0fc8b2108ca16c450087e30fd20964273898b1ac630ec678824303ce0e1c0c48dbb110e12d444a8a3b1b3a1c7441c8ccd09a6048c13d41eb854a01240ff85cf15b636742808c8b19862fb41278947096a07ac174885883d735341a48dbb199a09ec25c836883d3261458488f508a2262c4f885bf09d628f451f84911289079e20082e10895074e51c8a4904c106fe51f82c5146a1a44248841d0eb21ad439887ff0562261447a84a109ce25a4645809f09da0bcc0e941bd858a107454881bf03d207ac0f381bd06a2038c1588446822f2c7451d409d8eb2044c51c8035021e28d436c8259084e1ad43988249038a05445848a3f09ce027420e82c508620bcc08b84a111ee0d3c04f8c8b03a7110c453411783e607bc071409d8eb21ad43d3809d15ea21a2089c0350d5628ea01aca39021e28d451f803506b216541f9852f147625fc64086d913ca156422e846e806b) (ReplayFast.packedGroup 6 0x2461538917147a28fc4fb8a39058a249c64580931582326401480671696321467c8c4f10a61b0c40185dd123632e4264890d1b3a28ec0428a3511a2139c2478bb10036161c70e8923051626c44d58d63017636cc7178a33179e1ffc04883f10ec6376c66284fb19ca08cc0a985d71b922aac14b88e71a022cd42fd83b305f902966ce8ce51476006c51f8a3d0b0e38746d98e2f02a62aac63c8d010a3a067c1178d4c809f177448d883314f500ee01482a7122e28f451f89f714720b144938c8b01262b0464c80671696321467c88530d86123c0ac8133015e02b44018a3511a21384268812b003e006c1be82530b0e3874145899f136226ac6b180bb1b6638bc3e081cf0366147428b8d9d007602645dd85dd123632e4264890d009e1384268825315862ad404a87b8809f20cc53d8ce5009e08cc53c8d4d07ea12d414b8ddb1669013e51d8a39134e1074162843506da2ab414f80a3014e0294027834507ae013418d815506860f5443e8996807700a403382a7122e28f40498a39124e322c51f848f02b202bc0958253039e367451d85170a3a27dc20e82c5158232645a58c8519f2214c3618133015a23442708e1d124624944cf89b11356358c05d8db315d6371c51183a5086a027c1ba811512f600ec5198bd11bb6331404a8c290682180463584fb0b7624341a441158052367464c8067190a214c361880304a636cc5dd8a790bba353448d885b1972243408a4099947628e44d3851d083a094c162809904a628e41ba897b146602540218157063502661b68b19105a074c47d860f1466025463b40938052019c1298c85054e245c70e8a3d0516267c4d889ab147e27dc51c82c5017636cc64580931476367404c837117de2f7c03e886b1932200c20e8a4506ae034c3e0899b06ea14fc4bd8bbb14f2214c2ee8d4d0d86246c42d8cb9121a04560148067190a214c3618bbb0bba246c65c825314f235343bf8ddb01cf29ec21740d380da325204ccb85189a006404c8d9d1476024c014806704a6321415389171c3a28f44cf89b1135628fc4fb8a39058a358c05d8db3083a015c27384e5146a313c3ff81d30016214c5dd85dd140600cc6a6885b099a1b645848ae5187e376c38f81bd027e23145d04033803228e427f8033080220242a040999476024c0148253054e245c51e828b133e26c44d58927147e27dc51c82c501762bac64582f501a6021403e807706e2000c20e82e105e6269c04c88570dfa28d43ff80e50282025c09e80e705ea094c4918925023a266c3c2876307e2169c26340e794460bb41d1899b11ce2394476809f06e615cc3d7897f0db2103c4c284b11316012407f835300b6017408580d107c20912072ca17081d034e51d80930052245c51e828b133e26c44d58a3f147202ec069811d00ce094c1ad83dd05e60db44cd88570f8228d40e980590b92033a069c2f51b3a28ec049802900ce094c64282a7122e387451e828b133e26c44d58927147e27dc51c82c51ac602ec6d98c8b1bb610745228a2305c20bcc17683a315960dc46a6899b013e000c3e081e3193202645dd8059108606941f083c503fa06d466981150d86216c26680d3147e27dc51c82c50052322c2728a6f0ff60d2a069ca350bba1ffc48d857319721ad45d08ae50379026651f8a39058a074c51a84e50c420edc09d825b01fe0ce4045409394720ab417982ed133600a40338917147a28e44fb828b146614042148c8b147e0b14156809306e200f425b86431726326451d8d9d134e04a41a780e704c609dc072809f146a173c001899f1362249c04c80850dfa239c1df83c711da0dcc35a8573022a18f428e87b90535026601489f7051628cc2808a390852322c51f82c5054e245c51e82ad01262b2c6ce8067172632646428bd117c2190c62782a5078a1ec451a82531c3a26ac6b180bb1b66063c51989f700520a2c2808a39191628fc1628917147a0ab40498371007a039c131842901ca12dc17a8643172628d41c689a7054e245c51e802900ce094c3e0815b0b9e000c51d899f1362249c51f89f714720b14645812903a2147404c88fb036a04541a584e7081d026651c80d3019e016c0a78098831f371c1d382e107ba376c6a686d9019e216c0c784cd05290d3e5e88bd9190a246c5f0828b189e0a941538917147a38744d589f7017636cc6e38acb033a0bd45e88be1190a0f143d88d63147200a41708ddb1a9a216c26681bd1742231465c865b177a334a049ca330852019c129807d00ea2a94049811d06bd0ab601489f7147e28e4162828b14660afc0e28d9d147610a42808b930c860a9c48b8a3d136226ac6b180bb1b662bac645834f12ae25346ed838315960dc434a803d1a9a039404f82ad15ca0d421a7ca39146614043218a350852019c12982c5070e28e41628a330a02190c2148a35036206cc1a7805709ce103a1c3c35506e201f40498c950f810e0e519842900ce094c03e8075154a024c1ab835f80860e944cd80870f810d5602b84e7081d0d3e519842906e22a94049804315590afe51c8a3308520fec56b8370854f0a2c4fb8c8b054d044651f8a39058a158408882be854f00a451c8927145a05041b48bc7147e135c162841d05e204242b080570d7e01244a7895b06e2044415382bf96e218ec12c82be85d3025c0158434851728fc51c82c5069e))) (q (q (ReplayFast.packedGroup 6 0x117c0058853080a0f2c64c84a50c7e1b04361891b18d613ec4868ba10426339408781c3166a13c4032827b1656307c1a68dba815b28e44fb8357191628fc162804f06da00f464b8a3505de1b6434784e700761f42050c9f706ae28fc01e8c97146a322c51c82c5009e00ec0568357007a28e401d809313ee28ec01a803d191600ec684852513be279451e8129012a003c51f8a39058a013c20e84d702122854532805701b2028458b83a4815b0db4177868f09ce1b643e88029147227dc51f803d192e28d436c82c50d1e138426884e7083a010c18d8d9d147600d43ff8c4f1ac602ec6d98e2f0aca28446628ddb022e292403384031a9a321461f816308be002c42987e116120f2c64c84a50f1e338c57286c3123621c463584fb1872084c672810f186e029659a8dbb09e22cac03240938aca003c0148a3f058a322c5088ce70126025c056847a812b27dc51d803b1a12277c51e89e5025228fc6458a39058a013c00786650a4a0de41ab835d006a00f464b8a350ffe00a404a8b9d0c0a094c4cd863d03a202143b180a5001e266c1298a39083a0b140a08097027a15cc673824b044a086c2a780db01ba0e94218831b02aa1ee2052c0e3102a1bc43e8409592fe1a62044c0d318a500f664589f7147e28e4162804f005200ec17a82f105e60bb44d38089007a02c44bf8698811328e44d382ed05e60bc417a8a3f058a00a405281330162112451e848f0cca056201acc8b13ee28fc51c82c5009e00a401d8035012a022417a82f305da269c01e80b112fe1a6201eca39147e0b1402789a7146a1394023839b027611f401e83b7005a064201eca39083a2afc1d6803d01fd02c62b28a1119ce025c05480e48113025401a8bd1005228e44fb841d007628fc1628d63017636cc7178c97146a2f6416f82f70112003c021868f0db20384552831b09ce13442708c9919262b2c27f8d4d0fa2216c2b28a11099a0fac6628ddb1b3a100c0338c6b190a06fc1a08ba102c629ec3be837f021e30340f58233166a20e46dd84f1171a0192044ca3b147e322c4fb8a39058a013c0448665147a00a420e89df012602c402b89df006a28e420e8a3f058a02ec57580b101e603044fb8c8b11560d7452240c194ca2c3c50e40938aca284407c88930152339a044ca3f192e28d404a8a390076022427380ad0db21f42044c035005228e44fb841d007628fc1628c8b0626299402b84ed08f6052c35f8a3b057e0dc4174843501ae022405083a5012634242b28a1116a102c62738a3f192e28d404a803b01762d1c3e886ef0dd22a1c51d40ad8052107451f82c5191615944ce8a11143203e41f588931476100c5818ce704c6025c0af87b902b2126c4b74095806a322c4fb8a3f14720b140278029083a00ec05d8aeb09ae0bc40848baf14ca1a3c02b8a351676285427681411476052c35f82bf06e20d7421a81c501ae022405083a5012a267436c877516d9025668480938a4a27943574035991627dc51f8a39058a013c01a84d7178e0bc43478b3a806b322c51f89f714720b1402780a50046007c00d837d17a22f84014841d1ac602ec6d98e2f13ea024c2b28a11140e26b44ce8cc5006a376c5248a3b1b3a32146a68bdf08be0f1464c87b10d861294635890d1742025417a82f305da269c67381330152039204acc9707d61fb40568bd9091e025448d84fb06fe084c1fa8233166a13c4032827b12ee20ac60f87df1906257461b8dbb16562aac39f82030da102b64fb80290aca28e45248a3b147a20ac4bb801f0036319401d899d12de386c6b18d4d1422331401a845f1932008c5ef8be1190a0f143618c6b17421ec4252890d1b3a376c4d68a07191628fc162804f014a0df420e80bb1b6638bc4fa8c9707d62bbc3f68bd904760c3c60f891b12ba25441b9837f0406027439f86d08127322c51f89f714720b1402780a5015a376c04940ad805228e44fb841d007628fc1628aeb0f8634241ab80f3147614944f28a3d041206b40f28446814b28e451f8a3509ca04dc5b388d108fa00b4058409397a22f8464c81fd0046007c00d837d005228e44fb803b147e358c05d8db31c5e2bac0338c8517be0f143618093191627dc51f8a39058a013c05282f505e6269c332813301c9029664589f7147e28e4162804f091e00ec04a86d90fa1024e51e8e1b01e631942248c9717b2246c65c84c9121a024c0df8a7a8133330c0a9409594720b140804093975236746a68ce507ea08cc15a4091947e28e4162853f0a05013e1ad8c46807728fc0498a39124e322c48b8a3d091e056409989f7058a00a44d88aeb083a00ec0428077134e024451183a506ae10d404f837507e2013c5dd80c7018a03042c983eb14662a540218237101d013e51c89f7147e0b1464580910052019c1538093124e245c51e8cf91bb62b046e38d9d19322d2c64288530d86200c2c38e1d1356358c05d8db31c5e1774027891b197213244868ce502a50246014803b147601dc51f80931472249c6458917147a123c0ac8133015e02b467c8a35058a234427084d10256267c4d889ab017602445dd8099079a11c2048ca39147e024c4938c8b054e245c51e848f02b200a4033803b13ee0b145608c991696321467c88530d8602bc056880311a2138426882531356358c05d85dd123632e4264890d012202540278ddb0149) (ReplayFast.packedGroup 6 0x28e4162841d01260e8c050809b002600340118a3d00c6013c01a803b146a1b643e884e701c605140a4805112fe25940cc82f50099028e17a849f04a628e44bf89e314a6289c41a8c4507c206141738a8b062a1d1c43340a1812628f4031804f147227dc01d8a3f058a322c0488a350142322c4fb8a3d0126024451a8023147e28e4162841d00ea0e8c031804f006a00ec0fa80a3014e051c0a28443014a28fc51c82c509ce121435f82f512fe1a62052c6d90fa1028607186d90fa1008e01a8bcf17c200a40338c85078a1ec46458a3f13ee28e4162841d01260e8c04f8a3d00c638740278a330076358c05d8db313ea27c4575801b0046123c5a58293146a2f643ff8a03014202940a081f5026615cc64c89a7123632e4264890d0db21f444b4872f059a1cd46ed8cd91a9a28ec6ce8ba1155610bc0de84fb187a042c66240a5947e0b1407186d90fa10286033812b04a60ddc0d9806103b202cc51d80af17a6222c0718c6e809b015c02640958bbe015c5874091947e28e45b0813b026e139420e82c50122269c35f4093806a28cc64589f7147a022451a87ff1476013c01d8d0913ca32145e78be1078a2f645018c4f13b636740318a3f0b0e387451c841d058a358c05d8db31c5e27d44f886d90fc225fc3e88ddb12ca0664339898b01c60bd402480570d06050439786310e661cd461e8c2f01262eec4618cc50c0231ac4388c3f02a633240f74093990a2f841e28a030f6228fc2c38d631c5e0ecc09f8cb9099224340a98ce5187e083a044ca39147e14fc2418b6080c715844fb8c8b1472107451f84d7087a2f1c17882c509da1afc51d804f007634244f28525021228b41748057098200a425f846704a60222027c035146628e44fb841d147e0b1405d8aeb191626b44ce804f09ae0bc4084804900c628f421e8bc7145a13b40a086bf017e1dd40884063809e00a451c8565147e0bc4162899d135a00ec05d8aeb191629242bb8a3b1056069451f84d7176a252c11d828d087a223c276404f8aca00d45e78be1146628e44fb841d147e0b146b180bb1b6600a47178c8b142233146ed8067190a292412983c5147636746a687b1094a013c1ab8063074a025451c89f7083a28fc1628c8b00c60e9402783571422331401485651492353401a8bcf17c2019c64283c50f6212946ce8a3b1bb626744d68a331ac602ec6d98e2f0352266c0d88c9905e614fc08b87ed146a313c5ec81b51406246c635890d17420dfc119803d1056179460f80a1191628fc4fb8035179e15945088cc50052019c6428a39083a36745248d4d009e0d5c4cd81b1022e100c04981a9193214fc5ec891b135a26741628063074a28ec17987ed036a358c41585e503120f0c6808cd3193502861e483c31b760cd464185fb166a13c40328b2b171a20e460686d307662eec55e8130812b29cc1248a35189e2f6461f822d0fc233244868ba1027e0b641bf8213021e08cc01e8b3510562af42788065012a2eec05081a50fda045c17a82f30161028651d882b1b3a00a4508806704a63214662899d135a2f3c519803b1ac628e44fb8db3036a307c0e4859f07920f0c0ea8c8319a617ec0ef8c371932077204ac8fb026100f66ce8db3046638bc01e8a3e80c727dc0278a11198a00a42b28a391492353401a8bcf17c2019c64283c50f62129420e8d9d1476376c503899d135a28cc51f82c51ac602ec6d98e2f1916027c1c68dc700c6003c179853f022e28643f68a3517b2100c3ff8a0318d624345d08c39014206a464c891b06fe251c59a84f100ca09ec59589771056307c6dd8093145216f404a8c37042613ec6578cb11a0a1c845ef8c2f01ea1e2414687b9025e02944ae822b02a1029651c882b1686217c17a832f063902866d98d9d198a2f840338c85078a1ec4252853f17b2280c635890d1872358c5d08c4f14720bcc129841d058a2d4c124802b03e230fc218831b1932332426884e102c606fc1a082ff0efa0dfc08781eb0149018e4fb838d1b8e0d5c6628029147229246a68035179e2f840338c85078a1ec42528d9d1bb628fc1628d63017636cc7178c8b086a339c5818161012e02a40f88c3f045a28d46278bd908f6326436c897f199224345d0891b09a213840df84b105fe30e41bf8a190aee043c2018b350b6613c4032877d00c502564fa89f11aee35e461e8b7701be03f2049c53f17b206a464c891b14720bcc20e82c5005608c4218831b037e2e54268816314f60c02031c1e91655013e5088cc513ee00a42b28a391492353401a8bcf17c2019c64283c50f62129420e8d9d04a6376c4ce89ad007628fc1628d63017636cc7178aeb19160e8c1f3891d18fa0bcc1768ce713362c0c53981c50bfa2f640318c991406246c0168c6b00c224345d0837f046600f44bb845b047500f651e8e1d0b0e175c04e827b0ede2cd427d810e806b28e420e803d009e00d42b283e6806b28fc4fb803d006a322c51c82c5083a013c1d180d90862139c0848c97146a00ec36c87d0809f00f464589f7147e28e4162804f00760d5c05080ad001e04cc50a8093012902b60508023003e0df44fb8d9d14760d5c1ae8035147e00f464b8a350ffe322c51c82c5009e00a420e8d63017636cc717836d05de010c347831b09ce138436c80ad0aca28446628ddb022e292403381a5080635346428c3f15c2)) (q (ReplayFast.packedGroup 6 0x39e03b8ad28107222c4468a111472331c17a8a53147222140148a49198e0d7442a8d9d1422222c4468a35071222bc70e8a3d05ea35340338c8510a6002c6ed8db30ab2249c1f8892519da042c4bf85a7018e0b5c273898d0b3a24445e88083112e0eec6148c9904c23724361891b1776216c65c883301cd045e6278cdf1469044651c80ab111622340888479142200a41ae8a49198e2aa442a82f505da0bcc4578a3d19da294c5e584e7124e24942d38a3f07b224541628857032e01c4588874702990446014835d14de14f40d888891471038666482da81570d742b089fb1471009601287e114690096014811704a600942b280e102222a145088a730a7a2c0c055812107ce107451c40e1805228ec08c80250aca31840a38a6f01c216f40d8817b02fa159451c89a7083a04bc0a541479422009208bca3b18c2009450880290aca051c2de817702fa2bf43a78c630342069c62685450292045c51c414b92fe1a044128a39134e107421b880f0fda0c5c2d88872829328f44a08310828f00a40128565142229bc0d8853d022210d44448a38828b38bc03240e1805200942b280e0827715945088b50823300a40128565050600a40128565142229bc3f08a34822305943f08a34804b00943f08a3481cb046427b89ce8113020452387c10a4a06dc4e5404584fe089c1148280804b00a412980c10112011451e8979122e0394012804518c228ec0608a3d122e25e40148253023204ec4b2867314720bd420e812f1242184442481110b0a085a072c19d0d0201f451d89df02322d040728a6d147e0d740368087075628e209dc6e50dbe2a1c49a4045808a28e2098c5771432303a022c029008a01dc0988a3f0a7e1992098c029008a01f40ce82b900ee10746318c610342069c6268a3f022e2ca442b84e50cce149c4d3854504d205e43df4119836e1ae40114045808a00a402882530e9e318c63081a1034e313408c853f147d046608b8a3f0fea215c27282c5086a2204011826907ee158c0d9808f10261f04333809f0f7615140a0817702e20e641254117883a28fc42b84e5058a060408b888116d5039e3a080e6808b00a451d80c104a63184493811902ca0bcc02280230d7206dc3b2824b02fa22ea08cc025005203040448119005210044f58131086904666a6892700a228ec6d98ddb04a61d3c5448c8510a6002c61f8c4d147e03ec22086651932266c5698c2f00461b0c22d8bcf0d72216c6ce8c2919921d945028cc519720852044ca3b110a02244938029023204ec51c82e514760ccc0a28a3f0cca01dc0288089124e03040148119027628e451d833304a61f0463082e10aae153c10c8a3f09ca312c1f18317022229c20a2c927018200a45378a70827728e40448927018200a41298c6318c204ec37186e50dbe1be42ba8023141e13e44238a3f0222250c0a28a3a827700944bf8089124e03044b28611109204ec5074145908e25fc51c89d712220b1c16980ff065e1a02098c443147d04660608a3d0262046209dc885147504de51f84e5104104c64428a3a822305cc0bd824a811303040888029026204dc1ce8088826f28e409b807d00ee067451f88570a7e342a09bc0511472094c3a78c4d0f821eec09b8c6318c206840d38b55189a155c2a78a3f10ae1394162888114960fdc2b18813011e0c8a09bca6f0eca28fc07d8857032e1fec3424131947a04644428a3a823324d451d4111822228fc0d88114822306cc0d881190222245c51e81a718c631840d081b3036228fc0148a3909ca158c1fb8269058a220208cc8891471045629f843482230ccc51d40f3804603ca080c7650046272a07ec2530a6503ce2bd89ca804b15840b38c61147228ec0128a3f0b7a05ec08440e5939e008a062cc8501890386006801519ad037e5e78c2912362f841e28a03146632e424a8b4b0cf6037a06dccbf01b6330a06fcbcf0649036e1648a7a81b3254420240d7909228da068cb9d018f242c26340c186b2030451e8509147d031661b830d03d503060608a3b0aba156451c8855018a142451f40c5922e277c415897718fa0aaa060c0c105c228e2060c029080215741f440bf934e2f3205dc68b147902b62018256814f18a45dd40a5947e199c0ac8141015e1cb427384c0814732146278c3f079628d43f0878f1236214c5018c6b045a12546628bd113861dfa050c13f0485026e395846903f5025651c87470a1a0dc2049c5b101a1024653d8ce480eb008c2a6406182da06c40308aae80c7008c2c84061947628e450882f1196e24d2028c0670051013e5358415172d01364cd8a6306d900ee0b1832d15c100d61858a35189e1f841e94023947628e45758023009e02ec01d8035146a112402688ab111a2af426a404d8ac228ec66389df138d00d651f8a39058a322c29f803505e2158412c80f8806b27dc51f8a3909ca008c027841d058a02ec5758c8b01e6287403a804d191627dc51f8a39058a10745758023009e03cc03a803509ca00ec00d81370c2e0a12026c09505ea046451d403593ee28fc29f8a3909ca00a4027841d00760b14645806316c2022409b8a1d074601d40488095002a0ddc0d980610145008e0278a3913ee107401d8a3f058a00a46458a3d00c6024c50e83a300ea008c050800d002a0ddc0d98061006a13945b080a3012900d66458a3f13ee) (ReplayFast.packedGroup 6 0x82a104c0490a81068e5f083c51a0e280a028c051190a068a100c12b0ca218f20fccc85182a12ac109830902fd07b627688d103cf0e1418e41ad993232141948106831f2eec68a41818846236a0a9cd4d1ac6084a049c97f1222022c0494107979e28cc3be824f09e503de0d4816a80ff36cc06782131b762d5c03f8b2b0bc63032067cc8505b2033205ec2c9095101ae0358a3e809703040258a3d00c502362d885af072d01ce0f6836708560974536404b818230fc1e5804b17a20c2c4de80f7147202f45dd8201174a358c50887b106f6018c0338e1d14ee376c03984c9121a29dc6428bbb005228cc5e880f7011a28ec012849902fa192c6278c991a9a36740da84a903ce05fc10181ac817b284451d876500461ae40cb84991469012e51d80c102a622140fc8067190a30fc1e583c50ed6376c014807d14ee284451f86e3011a0dec129817d1932083c0318765004632cc305807502ce207c21f86c31972387442285110d2608244928b2509922ddc111889d0faa060409487c5046a06cc3e384fd08a636740258401080635343a08a391ac610744d38ba107ce06f41cf82c5073a0e3c5628b95020602f2025c25300fa033c0c781070b3628e44d3804a82a707e40608067190a30fc1e583c50ed629dc5088a3f1c5e1b8c04680291b6605f40478c99041e018c65986c3197238745dd84c90052376c2c38a391ac624345248d4d1b3a2e840a980db0efe215c0ef41f389921d040f98a3883f3019c0148a11147e1b8c03e80210032094c0be823f0f821d94659806d0102021c53e80cf04120f6c0fc41ad8bae06b2107cc99196625ca104c7fb0d09018e51d8a11122e277c031409997de2b2c04c4203997e24da053cc3f079630a468a878f014e2f420ffccf1042107ee51c807d00ee0b441b841f19b660fba053c0a7114107be2b2824883d7166408741478c5e094c0a341e984662e2449b41e590ae136a0f1c025041d077e51c81151111077620484348293052451941a3987e121c38f81a282d700a42b28a6e826b1b6461f83cb0052246c0ff86c1177629cc09a816b0409030e3fc80c2839330dc10981c394f60094620405f80be15020abc33b08f230941a384e706c629342a287f102821f4c165879e80f328f451c82e102ae00cc03c8aa0836b28cc5e88a25041d06b619f8410834f27544f789ca834b01dc06541a392360bfa019c0331461039601e806701c9057e00a886e824b04940608254814b019c0af40899652029203cc0790111055e0ab8a3083433454128419d880208ea0ccc02314c10136033804c832f2bf4130419184a61caa06bc6d901ad063e0fd8a308157284405540ad8a9e02b20c4c2bd1465049e0d88126830f008c365418180ce23820bfc1eb147105f6033886a82f7019c6428852814332140504179940618045ee41778ed21d9c5ce41738d6222a41b741698ffe24b45b84167804605a201acc3f006904960b381248067006c0194171953a2aba0b4cb450d95019e033802882cf03042e041638eda30620afc3770c0a1c34026415b8ff618143ce415788021bca0aac36b0032007434a415191fa202a0a7ca330bfe0a443ce414d92fe16720a5cb7d0f8105265b4865f06dd051e38687c082430d5c15b4119891a040c37940d5907613ba066c213018902ae48b807480ff321418f406f82ce05a40ca404180b6017406a403d86ba010401e85650156156457b888d111601bc2b2807f124e042c4248a5280ff28e40148cd90aca094c029406f947a245c037884914a501be2ac8af71116042a029c05312fe28e451f84e507b2215c0cb82c5083a0fc449288490b4e044448881b3011e1d1c18a8049007e2c443338187090205fc12540538a0e042a020c88b007a15940558a35111a28fc03783890a9e155c442802904a6019c1ae897f010628e42738cd9083a0b140a381a306ea21242d387cd09aa244449389c1136228f4440807f022206c40a483e10232048400d801d0672025418a8a3300a6010435880cc8243005c51f8a39058a28d4333883d0a8a00145ba8141012e0c540248121130a24fc67e41499472015c18e832f066e27fc41e4147807a15942ac8af7111a222c1f8810a824307143fc8c44823300a403e81d9010e01b42b8411186ea158c4d3836d11fa1864416859c80ff28fc51c82c5083a10cc478807e8217008c088406f946a00f42b280ab110a00a412980671bb6156457b888d111606cc03b808f0546039c0ec8c99004601bc1ae8c4b147101be6a6806f0106139c08583f1022315ec4e6410b947e28d451c82c51ac600a40338c85189e214c5e78c291406002c42d891b14661ffc1c48025034621242db86b1018e1f344c28bbb198a249c06f82510ca21d04565819e810731c4424840e80df245c26a8767139900f651c80ab0222020c445888d146a0e244428029198e2aa417682f319ce25fc2588a3f058a00f41518b9b005a20fa01eca35110a00a45248cc705ea28fc6b1888b111a0e244bf84b105e6020c1768b03038a339c4cd835d123a0fdc2018d4d198a376c2ac8c99004600f40148abd064e2a1a01eca3d00de00f44e980e706da199404b8544807b00a40338c85189e002c2528d9d146a00945198bcf0d6216dc6148bbb130a246c06f82510e8232fc01e406f8052222c1ae8a870af60de435b806f1111)))) (q (q (q (ReplayFast.packedGroup 6 0x8c08581770456277c70e8cd10806108c6ce8ddb05ea358c0338c85004a09cc13b8c4f0d82028c48d8ba1147e0dfc0f485d704a22cd410780cf186e33241098bd109f6037401d854080d316f4581816500861b04051891b174228fc1bf81e90bae094459a820f086230dc26884e1023d009e51f8029012609cc0e28a3904a600540098023021600640bb822b0a4a096c00b807d009a010c046837b1476334447e8af305ea108c0138afd12a2257403689fd0e0a1c1c51782d5025a01a448a4027805228e412980150026008c085801902ee08ac292825b002e01f40268043011a03ac1bd8a3b19a223f44248af305ea108c12c8227129a255c034812d0e0e01b42de840d004e06641cb4093805228e412980150026008c085801902ee08ac292801700fa013402184230f6901b601181c504e627f451a8a2f04c101a601480eb00ce01f41298023113a073c034806d0c0a03a40e2879c803325fc04980291472111400c4093805200640098a3904a6024c4fc8017154d024e00c8273043628e4023801314221b8c00b8a3f09d2108c4d38aa7025e00da00cc029002a004c12d8d4d1ac628e40308a3b144a042c0338c8504a6326451a8c4f0016214c51f80190096284408086ed002e2b2c292858b09ce30fc05180a71742324c42d84cd00f601341798043086101ee0858187032e2eec49180631c3a376c011876504fe28440338025193202146ce8cc303d2175c12a8b35041e02f43b180d0803328d436c8d9d00c2026c2c584e71472004c00b8029124e0054009825b1476006451c8a3f05e6010c218401986da266c5818ce70252025c1318277005228e42118a3f00ce094c16288810226151424684ad0a02024c04a801900fa01ec0ec851d01da02e419b8104813701842c584e7147228d451f869901360bcc0218430813700a46b18a3900ce096c6a68c9900c2004c00b80a3174233146428c3f07961b0448d837f001612944868ddb0846005451a8a3f147619941b68b0319ce025c1318277017600a451c8423147e161c7178253058a02c42a2839d071612342568db31b8e140404e80931c3a026c04a40bb805228fc1f684ad0a89005e00b8357017d01464ef882b05190056014825b1a9a358c51c80611476042c0338c8504a6008c64c8a3d1c3602ec03189df105608ec48b897719c633141158ddb141a281c0db87670ed205dc537817b0fbe28d4627876b01361b6425284cd0d8a3674146898b187e0a14051813511f623cc5d08bbb09260dfc3bf80510e3e054c108877d019a175c606820f01aa2d5c0a24013801a004c00a8246850b00a41298c3f07960c2c24386c117a22eec4618834850733c410885d704aa2cd41078d1084b700a44528a38815b00a428e84cb015901962788064849b33245dd817317a10896664871f04b62f4210dc02904a606c40b0824c80c300a414180611166005c112406180520a0c10d822500c1086e141821b005208940d8816d0275091e014899b01ce0db210dc28304361d940ca822484370a0c10d816d044b00a42b0841f05f210d43bc879b1336333a10dc56105f200a451a856104a6091c0118a3b044e249c085821b0a4a019c51e82831336159c1268277050a0894014899b01cd08961b682b30252050431e879f044a1d0c1fb867f14710a162b08a3f0046089c49383d114710a0e51c8043021228fa132c95f12b2088a0b8c029036e1d940b841958052004c00b81b102e1042e1ae8a3b15ee00f40858195005215940968281142204a429e888914710656014810b136a26ec2b28a3b007a04b4445888d15ee0d740118a35032a0d741428a38832b0a0463e838902522ff4543840f12fe0dd42d38a390e0e222438787130eee057a085c2831a9a28ec01e812d110a36cc445888d15ee36741ae8067190a3264140810b0256212461f827912fe169c1e589110e0e07f41e28265032a00a41418a3b007a04b457b828111162234085884906ba094c51c828514a6249c0294195946a028c3608731192618fc42d87411bb628e46b1828519c62e840ca8e1d03790a162b089fa85070d740148cd91471042e1f8810a850328f448b864881871fe43b280230f3a1824061427f94222494113427b84a600a20f8c3ff03c207c2130c5690c050976011837b07f20a1a05ec02917a206d410980bc83c730fc0f1425b99662eea060cc85063205fa04cc0c11c5e28446ed804b1b66367404c40638182018a0d3c0c1034d059e060816680f3030403c40e581820392080c0c10201014e060805280c3030403040b18052003c05840f3818203ca12cc0c1165d02ae06080aa821703040854065818201920dec0c10379067e060819e84af030421741d38182074a04ec0c101390956060841084a3030413d424f81820a5a0a2c0c10289066606081988487030440f41878182061a03ac0c100e908ee0608b2c846f03046504235818224d2119c0c1168d08c60608960845703044c14229818222aa113c0c10d71088e06089c4843703044e542198182271a108c211147502f664282af017a30da082c41b020a10ea10bcc851236070c16c8caf1962313436d87ba8123358c642800b1b6608b40df84c9121a30e4119876f012108561bf82328327064c1bf41db83b62b2a107c33514750336642891b05fe03320c5cc8519e20c340c5420b95ce) (ReplayFast.packedGroup 6 0x13244868d63146a0094452804d0216061c0808927008d013666284fb19ca07a42eb8255166a083c0bf897f108e1df40268c41124a01a2036cd4d1092211c5d0857b0446096449280691882070c06d821303d2175c0368255198a2cd40cb820f177630dc05e8163190501ee4ee8bba808f149423a4043805232640338c85002e30fc1e586c11236004c5a58047198a13ec4bf801b003e01ec51e84a71c3a200c62788530d86028c264890d146a1b646b18a39021600940118e2f0086162c6ce898b131a33940f48ddb0bae22540928275175a2cd4107817f0efa31043bf81bf022e2eec5e8861f0b5e31cc11b86990e3a15944a388a51b66115c2c480688087004c00b807b147a022c51f8a3905e2158408480430ef1011e009801700f628f4045897f025628d436c8a390846042c0118765030e09fc3fc822b147e249c4918525091e08bc0c180470ac20bc45e28c5906ae16741b7837705dd011e0148023021608ac033812b147e123c0c18525048628e41be858b09ce0b1410080470366269a045c97f146a1b64085808b030e28fc4938127091e04cc68b858a811706542c58a3f09ce123c09984430a8901ee0148017146a1b6451c84230026007c00d837d0216094c01189df0476245c0558979045615940db824510561f7c1f683eb023a0bcc2588a3f067a091c05481dc808f28d4011858b09ce262c4c6831309020c7402481410f3e0a1c397865d059a2e7a01bc077016500be01481e506ae0a7a00bc029147200bc2b28a1102ea14f400b8aa6805f28e4009810b004608d451e8047005e13e41ec402f805e28e401b804789ca28fa01bc029147203f40738161134e0aa4553402f8026042c11a8a3d1472061c51f892709ca0f62009c029021628ec51c80130aca08d451e802f04e6011c01b8423147e018442b850114be03a2030c10b0aca08d451e801d147228fc2728857057625fc097831505ea2dd404589110b6200a412981fb07c2032a01bc037005e28e421182e1076a28fa01bc029005e111451c402f9932018403380a31ac600dc5d0802f198a3214627800b10a6009461f83cb0f1e324c264890d146a1b6451d810b0026159411a8a3d147e161c7178e1d147225fc308804d124a01a410b8213031608446ce80cd041e12d41278ddb166901b608582351c3a019c64c8ddb0bae093c59a820f1b3a0312034c24d0e3d01362b2802314a21a64424857a806f00a4129804d011a00a46a684010026155c2a7897f021628ec51c8423006e28d436c8a3f0aca08d451e806704a6008c03e80eb032200c41818307060a266c3e089ff0442021c0788a8f12521ee41c084730e72249c383812d01c9013651c8d4d05c2018451a8a3f09be1b64009856512fe18440858a3b084600dc11a8a3d09fe05542a084e70ce6010c2078083124e21241bb80f306da14940948aa0806f28fc51d810b0026159411a8a3d147200dc6a68357053d00de51f8a391476042c0098565046a28f401b8357053d00de64c806100ce028c6b18ba1147e28ec08580130aca08d451e8441000200bc6628c85189e002c4298025187e0f2c3c78c930992243448d85871c5e387451c835705da367411e837f105a07a401b88fb029a376c2bd85d70332093c5e88b35199203341074037804a30fc1e5878f0216159411a8e1d00ce32645dd871f019a083c25a824f1bb62cd2017c0291932018403380a3190a313c0058853004a30fc1e5878f192613244868a35147e28ec08580130aca08d451e8d631472289412980230eca08e4025818704fe08fc5658927032e108c2a78557005e0b041ab82ed053e0a846a6837117420d540c083fb00ae01ec5ce809f02b6051c2688aec805f00a408580130aca04042928061146a061c0cb89270096090451f8a3b046a28f451c8253009a353426f8401016a00bc5508307025200da026c0290026155c2a78a390846042c2b28061146a061c0cb892300962b2c11f82411932019c0518c85189e002c4298025187e0f2c3c78c930992243451d8235147a28fc2c38e1d1ac628941298ba1009a0dd417980431452150403d8371065a1f0457680c3013101360148c9900c2019c0518d63174228d40858187032e2eec009856502021494491804b1596376c0118a3b0eca09fc6428c4f0016214c0128c3f07961e3c64984c9121a08d470e8a3d144a094c03d804d06ee0a0c06881b5042500de0d2836c804f28d40338c8519322f64255891b177613ec47d8d0513d225fc36c836480332cd4127401586ae0a82009c01304e60052009c061004e28fc0258a390026006400b82f5084600545638aa704360aec01b4015805230fc00a8061004e0064085818712ae012c5658a3b004628e40bb822b13be149412d8cd10806367400980171bb60bd420b8d4d1ac628940338c8504a6326451a8c4f0016214c05180a700d22e84649804310b60134266807a80d3019c6428c4f10a6002c51f804b1596284470e8d631472326461f80a3014e08945d0891b1926330c42d84cd03d2175c218825109a2138459a85b30392083a013c0291476008c030810b147200640bb822b13be387412d8cd10806367400980171bb60bd420b8d4d1ac6019c6428c99198a30fc1e581fd094a009c56584cd00d200a4662825b1a9a326451c8061003230fc1e581fd094a009c2668acb1476)) (q (ReplayFast.packedGroup 6 0x19c6428013179e2f841e28a33193200041ab82ed004e00a40008357003e1da40db80111476094c539802f124e26a4029402f805206dc008825314e61da43b38b9d14a5009e51a8bd902e6246c6498179177631ac5d08d9d042a009c0148765198a019c6428013179e2f841e28bd9192631ac6ce80251932246c62781a119ca084c0f88917136e387425a82551bb62cd2013ca53004315944dc401f9472007c1ab829f147d007e01480210aca28e417080ad08021da43b38011173a10740068007036e28fc162802f051228d4026840f124e0fc427383750642015c1b6801f107900860148a491471007e01482c500ce094c010807d13fe1f0410e80d3010e020429a8a8e801b28fc014800d06b6019c0af809f036e094c03b87c1011e001c6d98765198a004451d8c8500262f3c5f083c5193207f408585871c5e007c2b2816b03de2f646ed891b192631ac0f98a391ac6312c42a89b91a9a367417a8ba106fe085401385270a6a0e4c6e3809d1c3a25dc028837d0f6e03d4022401f94720b1400f80290ed21d9c0088b9d1472004c51987ff06b6019c0db825300ee1f0451d87cd0db2103c49389a912460fc427385b70ca2011c66c8ae500a6261200fc029036e094c03380770f820d6c0478769002228ec51a8a73003e249c4d489231472107416284e50ca2127c029401f80521d946628067190a004c5e78be1078a31446148c9318d6023c0db825300ee1f0451a8a6f0a9e155c0ed8601000e004451d810b14e608d401282330a4a30fc00f8cc905b21fbc51c8d63083a0b1424f8d4d1bb6067a00bc04d146a215c06440078ed21d9c0088a3b0216001c1ad8041046a28f403080170f9a28fc51a802f1471005e0208061000e0e741ad83570052004c0088a3b021608d451e8a3f0ed20fc41ba82cf146a26a449380ad08021d9c5198253173a074c2078a39090a005c52485570231018601480111476042c02082351c3a28f40038d9d1bb61e0c3b28cc50ed2019c6428013179e2f841e28c9903fa28cc0128d4d094a28fc717858700c226a41f88375086a215c51a8c4f17b2074c48d8c93177631ac0d08741197e080c2eb824f166a083c0d682ae80c3010451f80111476042c11a8a3d000e013451a8857022901363b487670f9901060148007073a0d6c1ab87690ece1d940db8011136e05ac09d8a39146a2e742e680b109ce10d44d3802b0721001e0148a3b0f06004c519860b0eca33143b48767036e019c6428bcf17c20f1464c81fd0216094c51c8cd91a9a2e7425280410aca26dc4d2816b0276281c50681ef1372247462b8a3517b20bcc17684031b3a246c6498c6b0e8201340308029002228fc1b087690ece2e740db8a3b0216019c12985350742057c332836d012e1734091898b000e03d43a889010f8101866b18ba1004e0dfc49b4041805228e466c8a3f058a004451d810b046a28f43b48767173a10743c18765036e094c4bf80470af60fc4000861104661a644a183950a4a28d4122824b10ae14fc1b6807100ee057c00f83a100d60614598806101fe0f840208370804f00a43b28cc51932019c6428013179e00440db816b17b2246c20e85651b3a33646a68be1078a324c6358ba106fe042c3b48767173a26dc4d2891d009a28d41b089b905da0bcc12981ef038a1a7c6ed8a3b1466008c058888900e201dc0ea8069028202bc036879904261edc33d802680db367451d810b00460504057879915961edc61b820f166a13c4128897700a101a607185cc809b00a451e89770339011e0148d63002228ec0858235147a28fc2c38e2f1c3a1da43b38cd9173a35346ed8765198a019c6428013179e2f841e28a3304a6009464c81af14a6249c4d48053146a313c5ec81731236324c0bc8bbb18d6068454082131b3a32fc10180190bae340c5eb824f008717ec59a81f9041d00de5d08213003328ec67881ff186e175c1078018802328e4008856105e200dc0b680f8806f00a451d82f10022004c51982530ac2042c0118037008614944ef8a3d008e061c13f8167112603e451f892312b2029442b80c71469011e2b082f10022065407c4037805206dc3b28aae802300dc51d8a390022135c51f4011947210740e0800d002205c417d816f002628cc2b081690216008c02189df147a08c462c8a3f0a7e042421e804907a2261412e8bb306e6209413288188087042c011822a806f28ec006801102e205bc0098a330ac205a40858023045608c44ef8a3d147e00dc1718a38806f072c0f085ad12fe2ecc29f891112aa101200fc02900ce094c0d980368027004c51d4017946a0dd40858233124e28fc247836d024e04cc2a284e7081d004e00980430046257c4ac8177044d004e01480131472367402182f51932019c6428017187e0f2c360891b1696200c62788530d86028c264890d1ac6007c08580231bb6011c2b28a1102ee22945d58cc50456353447e84fb13be33941098e1d03d2175c1288b35041e043c61b80c11af2320c38f884d00f5011e0148ddb002628e46ce8e2f008632640338c85002e30fc1e586c112362d2c4018c4f10a61b0c05184c9121a358c51a801f003628940858025004608d451e8e1d094e01b40148013147e042c11a8a3d091e019c0958e1d1bb628e46ce80431932321400b8c3f07961b0448d8b4b1006313c42986c30146) (ReplayFast.packedGroup 6 0xdc409b8a350ff2007e0008029147e012c2d28a3b002628f433386e3000200a451f8a33084603ec151853b03122be451a86650092056400bc4851781004e0008a33147e071c50882290ec900460a58000801f00a4000826b00de1452006c001147e14ec1628aa2800f000429581ba800336746ed8067193232140098bcf001a2f6448d8be1078a324c0078d4d03fa216c6b18031000e005c6628d630046042c000801f0446249400780131466003451a8a3b124605cc5dd8d4d00ce32145e78be1078a2f646498c99123600bc008894d004e32fc4198494802300a46b1802f001a28d400886ed0216004c5198167009628e40118001003e088c492800f1476248c0b98bbb1a9a1ffc6278067190a326461289fd0bf2037c64186b2802f00440038cc51ac628e4011810b0002003c51d8d4d0456277c70e81e90bae005c59a820f0076042c0098a330022059c02580230002007c11189251246249c0068a35147e1ffc51d822b13be28f44ed82431af22e146418667029e17844bf8b9d02ad00ee61b8213007600a4011810b0002007c11180131466003451a86ed02ce249451d892302e62eec11589df147a019c5e787ff189e1494129894d173a27f4302870d02b6087c33d81e2807725fc013403190e21d041648cb8805f00a40068a3500221bb402580230216000400f8223124a003c0098a331476248c0b98bbb124e353451f87ff189e08ac4ef852500ce321464c898112922e2c4fe8acb01be1aca013c0230216000400f8223002628cc0068a3500221bb44928a3b124605cc5dd8067179e313c11589db0486162c4c6898b0d06078a003c0291ac60044011810b0002007c1118925001e004c519800d146a28ec49181731776353411589df147a28fc2c38e2f00ce32145e78be1078a2f646498c991236313c70e802518d6068400381791742084c0f480190bae340c5eb8043002d007e0078d4d1932004c5e78be103fa019c64283c5001a2f64649885b002228446628c6b0e82376c6278a3b0046042c000822b13be38740128c3f006a332465f8a391ac6033c0f4820f0bae2cd400b400f80521004007801f05c228e2007c029001a376c0088a3b0046042c000822b13be28f40568401146a28fc2c38e2f00ce32140098bcf17c20f145ec8c931932246c51987ff189e38742928253004a088c4938923124a08bc00781670d8e33145dd860118d606843f7802706ea00c41758a7907e22dbc2bb86051596155c14e81190cf611d441981cd020e30fc657827104fa0062013c029001a28ec011810b000208ac4ef8a3f0a4a019c1118927045e004c519800f124624943638a3d04a6009c5598435025211d42468078804f00a40338c8500262f3c5f083c5001a2f64649810b146600440078167198a31ac30080251932246c62780230002088c49189250d8e2eec0d087ef147608ac4ef8a3f0a4a249c1178ddb147a094c2c38e2f1c3a0b0c66c899b1ac22c9c6658acb003206b461d401f8aca15da007c029001e00a4011810b0002088c51d80131466094c1ba83f10332181400f400f804e008c0858001045628d451f8a3b13be28f4161800e804f10d46258a38803f1c3453c400f805228ec011810b000208ac4ef8525147a004c5198253001e029406b8258801b007c0068a38803f00a451d80230216000411589df147a28fc42b8a3905ca10d466c40179c3a28f4128856504a900566d98e1d147607a42eb8e2f04a202740f58b34801b00a40138d630022007c4bf8c9900262f3c5f081fd1a9a33142528a3b0046042c000822b13be387451e852500ce321412980251bb600bc2b2854f0aae294451f8e2f124e248c162858710ae139429f811507b2220400a8377036601dc047836f04f22e7466d81d1099a30fc2d38967002e00340778c6b0e322e8462880e10031005601480111476008c08580010456277c51e8a3f058a294449388810b0e38bc2ab854f0aca376c6b1897f083a353470e89db0486019c6428013179e2f841e28a331932269c1b68111063a015c00a819900762fbc0868bbb0d86341c2558c6b02f22a041098257003236cc6758ce3100a263a017c029003e29bc29e81b103be28fa013c029003e28ec011800106f22494528853d03be28fa00fc0111476008c08580010456277c51e8187124e28fc27283d910ae0b140098a331186012c20e801f0cce079c01f89a701fe017402d80b6803f00a451f8a3b0046042c000822b13be28f442b81150a7e139416281871246249c4bf827f002628cc3fd854509da30140fb809f06de057c088401780ce32140098bcf034500360098bcf1a0d001e6b18a3900ce32140098bcf17c20f1464c891b1926064a000c0291476042c0118001147a08ec2b28a39149235340134001805200340038db30eca33143b480111476019c6428013179e2f841e28a330216009464c8a391ac6007c6a68001004e08d400b8e1d13520fc451f837506da215c51a8c4f17b236740e9891b192605e45dd8c6b03422e841098ce5042a07c425a82551bb62cd200bca3f000200340088016804f28e46b180070eca33140db80111476019c6428013179e2f841e28025193205ac6278bd91bb6367461f822d068200d46498ce5199238bc048810f00fe2cd40324001803e35343b4876700222e7451c8d63000e36cc3b28cc51476))) (q (q (ReplayFast.packedGroup 5 0x1b643e84013800200a40be8a3f0cce003c51a83710db200a40008003147e09bc26882a3134e001c004856509ce05743e8892702420012004c029000206a44658130800b00040148ddb0006019c151836d031205f45658d9d134e139c0078c85001633140ae8a3b147e0b1420e85871c5e1f4448b8925124638740138c6b0992001427f8d63121a35340118036800b00a40008a3f0412005c0e2851500561502001c00102ba28ec51f82c50a76003c51a80130ffa012c3768a110006199c00484e70fa2249c4928b150772005c1b881410b6e001439683f1150e058c3014009800228fc29d82c502ba012c00186670036002420e800d00d60ea41b88441031a0bcc18e814314ce07d200dc001078228fa001c0010052376c00e801b021a2e146268003001236cc0ae8a11001e28d4376804b00261ff451d841d147e313c033897f0bb632146b18bbb0546214c0058d15140600ec49389171c3a09ec1368bcf07660284264890d005e139c25880331a9a36745d081bd161218fa01dc00102ba25fc0078a3514221bb451f82c5083a278c3398056805f000451f82c50a76107421989a703d900265088a3b110a01d4014800102ba004c0338a3b110a003c51a86ed00961ff451f853b124e248c5a28b1504f606a400485b707e216143038163037218940a3826f040e0834018805906e22f2404440098002004c5a28923124a00bc0078a35001228ec4428a110dda1ff451f82c50a76013c39b8b1101ae1db45468149034e24145c340318052000451f82c507ee100c25683ae805f00a4000815d001e28d4376804b00261ff451f82c5005e249c01880290002003c51a803b0e6a1cc4009802f168a06a413d892300ce28ec44285b70cb20fc42c28163037209b4231403b80520004009800f146a1ff40ae802f0352248c493806714762214376804b147e0b1429d804f0b6e19641f88585028e09b40444031802e09b43334017800228fc29d8a35002e0ee2017ca3b110a284403a4023987e0f2c3608a350fc2313c16c871f022e2eec2bd8198801f000400780fb0001003e51e80231476018c48b80f7044e003c3b487671739009e4298a35140605cc0c74013947e0004014801314660a8c013844f089a0bba013c0010026009c0ae8a3c804f009c000853b147d009e000801302ba0da40008a3b1466004c41589df147e071c65e86d51422245c0008029130e28fc51984230b4a08640db8831093a04e44a0820b06f601f4039401f800210cc21a40138052000400f81c51476004c51e8a3f004e0a8c2238664804f000451d8013147a28fc013853b1629009e0148001009628ec0098a3d0b4a) (ReplayFast.packedGroup 4 0x160078a350db200a40008011147e134415189a7002e004c1368bcf0016153c1378253083a0014081801500aa017a00ac01d040e005200ec00100520a8c4d38a3f04de107413484ad0662158c2a080390869001600080290022008451f84d10546269c00b801304da2f3c005854f0aca169400e84e704de094c162853b001e28d41dc800502820d5c15885630e720fdc018870916fa279a00ac25f051d0046014800102ba139c51f84d100ce0a8c4d38017002609b45e7800b0aca1f4449180210a9e06a41378253147614ec0078a350336083428b848b16020044002808501060d5c58c888d02a2158a005c0290002376c0018cc500ce32140d4817b001e313c6148a0318d6367415189a7001628fc1378253004a057429d841d0b0e0fac4dc8a49198e316450c88cb001207cc2018d4d00222df461f803501da12b408d8b01010a332465f838f0caa0052010c0290002376c0018cc500ce32140d4817b001e313c15189a7002e004c1368bcf1852280c6358d9d147e1344273800b04de094c012815d0a7610742c3892715721f442b2802107d6292450c88cb001207cc61f80350806353416e811b199232fc230838f002b358c09f8014802f00040148a3f09a2139c001806704de06a4129815d0a76003c51a8b1503ae249c28b80090aca)) (q (ReplayFast.packedGroup 3 0x12c4016801e800b00a40018a3d12ee245c4ef882b001e28d41148449053215dc3e5819d04ce2e72001c0290002000c1518a3f04de05f40d48253058a14ec20e8005001a01ac09e89a7000e000401482a3147e14ec162800500d604f44d3841d00ad001e1b883a9000e199418e843117b60cac015800904d2097c1254005805200046ed800302f6019c6428a3f04de05f41298025198a057451d82c50a7610742c38e2f001e313c51a84e709a200141bc8443027a06ac00d8b15137e1bc43338c3f159636742d2826d12fe103c1e58bcf1ac612c4423878f045a00d40bc8ccb001215941028e1d0032084c6a681730065) (ReplayFast.packedGroup 2 0x28e451d8001005206a41298003147a003c51a882b13be245c4bb8281025a00f40028003147a277c140812d007a159411a40058db20014508813b08be092451981c5000e23f42f2819d183e03642a54007805200040078a350db20a8c48e857705e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8084004006000008020000000000000000000089000000820100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8084004006000008020000000000000000000089000000820100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084004006000008020000000000000000000089000000820100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 59, 84, 87, 91, 173, 183, 205, 206, 218, 230, 235, 243] 0x8084004006000008020000000000000000000089000000820100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
