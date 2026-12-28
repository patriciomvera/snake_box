import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18c7112ae)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c6284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x11718d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x17e2844f88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235469855)) (.fork (leaf 0x1021f43a86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c658c7)) (.fork (leaf 0xe21bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda1ac32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bf)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c6786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f470881)) (.fork (leaf 0x17a2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x1f62ec5583b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x2022043f861) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1141fb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de3446784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x10d1a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c668cb)) (.fork (leaf 0x107169) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b7)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3945686d)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x15222414809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7e881)) (.fork (leaf 0x10d1b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x10e195) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x20230440841)) (.fork (leaf 0x1f62ec598ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2844e81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c22844f899) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1722dc53897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822c456831) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce19c31827) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c69857)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1131ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba35462855)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x720dc1a833)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e29c4b837) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2b45288d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822f45a8ad) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b3)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639471863)) (.fork (leaf 0x1762744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16629451883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762cc49833) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2ec5583b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c6589b)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x5602c)) (.fork (leaf 0x17e2e45b897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1d3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b454831) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c69857)) (.fork (leaf 0x15623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e470881)) (.fork (leaf 0x16a2cc52835) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10d1ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb215c2a853)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462895)) (.fork (leaf 0x20220438841) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x108a0f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc79873)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b435865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19422825) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d459835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c634c61883)) (.fork (leaf 0xd619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f87d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45a839) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1822844f891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1722dc4b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e234467851)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622b448831) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1f22e45b899) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x5)) (.fork (leaf 0x1ea2e45a835) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622b4558a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c434851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x10f18d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18ff1862e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ba3346584d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629451883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x18620c21803)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca19431825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be2844f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62ec59893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631461883)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be344678cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x87)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45582d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x63e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x114a27)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023e478881)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133836))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(finish h)⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043f841) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62d459893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be33c658c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1101a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844f821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2cc53897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b45288d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f859) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1101d9)) (.fork (leaf 0x19e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x19222424809)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc78881)) (.fork (leaf 0x10f1b3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba15426845)) (.fork (leaf 0x1762cc5583b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xd619c31843) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2544681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1762d459893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d44c839) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4c821) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x1ee2e45b897) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2b45588d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045f8a1)) (.fork (leaf 0xce19431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1942682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc54839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20238460881)) (.fork (leaf 0x1ea2d459835) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1161ab) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc59833) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c437831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2ec598ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239454869)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2dc53837) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2944682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b5)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3346584d)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744681d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d454839) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b234464889)) (.fork (leaf 0xe21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1822844f899) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc32855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x118a2f)) (.fork (leaf 0xd619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1141d3)) (.fork (leaf 0x1021e43b839) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b899) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x19623445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10f1ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235462855)) (.fork (leaf 0x20220430841) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc59893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3182b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bd)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f821) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2d4598a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0x124818))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45582b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3a473867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea35469855)) (.fork (leaf 0x2022043f879) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x102151) (leaf 0x110a1f)) (.fork (leaf 0x1762d459833) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e334658c3)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631461883)) (.fork (leaf 0xd619431843) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235469895)) (.fork (leaf 0x102a03) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b42682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc4c839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x85)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622b45588d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20238440861)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de39c718a7)) (.fork (leaf 0x17e2844f897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3544a855)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62dc59893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1181cb)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227448821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235464859)) (.fork (leaf 0x11518d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12620c09803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2f45682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106620c8b6c849f093c5b5443f937a1824317443b96ce03f425482de88730eac1d3829a886f05ac5b34431919a306c468442f91ba235c14e442d885210ae28384d28847142c5888b68882b258420a441b87ce0f341aac35506ae0a5220cc3f3128e10564b2829c8827107421b8af5081510465b485090112082a207cbc30ec1103628484d2881720f45328a20881323cc47b829687ff134c1fcc351069e0a521f9cb6d128608cc4a3433f867e0cec14a4343868a0d0c14a43ef86260c6414d43eda006404a17ec2fd1c990f6617e8e4a87a30bf472443c385fa391a1e0c2fd1c890b061608d5e877f0b046ae43bd8582356a1ddc2c11ab10ee61608d5685970b2c6a843af8596353a1d0c2cb1a990e6e1658d4a871f0b2c6a442cf859e34ca1c5c2cf1a610e261678d2e87070b3c696437d859e34aa1bcc00b1a450dde1738cd886eb0b9c66b436585ce33521b1c2e719a50d7e1688cb685af0b5c653435d85ae329216cc2d919310bae16c8c96859b322417582cd18f50d6e1758c7686832d7c2bc432f87be0f32196c34b05290c9e336866f16f50c3641d8a6510d90c2615085bb11fa16ba180ce5f10b2398217ece410002390a16fc16716cd00a6179802905f50b565b2870b17de1c22169ccaf196201fe2e2807f16d9022e2ef808b16d10b3e69382a31a510b2e6a28d4701ff2d9c07f86ad16d10b1e69a8bab1a6d0b0e6b08d63025f04bc5b342c19aa60aac6aa40f39a2e34545d28cf28017002c6828d1280170bf407982e719b60b9466682df197a0b5c65682c705860b2c16782d30582002c808900f1879002e0058c4a85830b0462c42d385a6318a167c2cf18e10b2e1658c8085870b0c64842c785aa327a079c2e705ca0b4416b82d919de33c466f8cd91992332c6608cb9194e326418082cd058e31e463d8c7518d203cc63343019912191c64242fd85ce0b941688d011a0633cc1768ceb19b2332c65b8caf173232c2176ccf319ba2e8c66f42eb85d6319414f8c6685d70b1c63442e7999e0aa466842e585a20b7c65d42d185ca0b9c16882cd058e322c6468c8518f231ec63a8c6901da319a173c2d919350b9616b8ca885bf0b7c16c82d519390b7e16b8caa85b3324c0018c9485af32841508ca285ab0b0c1688c8e85870b2c1618c7e85970b3c1658c6e859f0b4c1678c6085a70b4c16a900f201a30ea16ac00b18910b4e1608c5685a30b0c1668c7c85870b2c1618c6c85970b3c1658c5e859f0b3c168900d201630e2168c00b188d0b3e1608c54859b0b0c1638c6a85870b2c1618c5c85970b2c166900b201230da166c00b18890b2e1608c52858f0b0c62d82c70596401c8028c328597002c62042c78582313a161c2c3058e40248038c34858f002c62142c398a20b065b08c4c80172d7461f400980122fb400542bd80122fac00542bb80122fa400542b580122f9c00542af80122f7c005400780122f240054005800a2e2c00342ab800a2e2400342a9800a2e1c0034003800a2e14003400180022e0c00142a380022e0400142a180022dfc001429f80022df4001429d96c62d7c5bb429b96c22d745ba429796be2d8c5b9429596ba2d845b8429380162d3c0044291968a002a147cb4100150a3659f800a85172cf40054289966a002a13bcb33001509a658b800a84cf2a54005425d93ea002a123c9f3001509164358006848321a4003423b90ce001a11bc865000d08ce431800684632184003422b905a000a10bc6c5000d08363618006840b1b0400342038d7e001a100c6bd000d07fe35c800683ef1adc00341f58d6a001a0f2c68f000507463468002839b1a2c00141cb8d12000a0e4c6870005070e3428002837b1a0c00141a38d02000a0d0c5f3000d06162f8800682cb17bc00341638bda001a0afc5eb000d05762f48006829f179c00341438bca001a0a0c5e3000d04fe2f08006827b1694001413b8b3e001a09cc59d000d047e2cd8006823b166400341118b2e001a087c595000d04362c980068217164400341098b1e001a083c58d000d04162ad80028207156400141018aae000a07dc555000503ce2a9800281db154400140eb800e153c00240e7800e153400240e5800e152c00240e1800e152400240dd800e151c00240db800e151400240d98006150c00040d78006150400040d5800614fc00040d3800614f400040cd800614ec00040cb800614e400040c9801214dc00540c7801214cc00540bb801214c400540b7801214bc00540b5801214b400540b38a4e0022058c525001102be2908008815b1454004409b8972002204cc4b70011025e2098008812b10440044093881e0022048c40d0011023e2058008811b1024004408385aa0012040c2d1000901be167800480d70a7c0004069853a0002033c29b0001019614a800880c70a4c0044061851e002202fc10f00090176082800480b7040c00240598136001202bc0990009015604b800480a70254002405181260012027c08f0009011e0468004808b01a4000403b80ce000201cc065000100ae030800480530174002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1e045b446a58e1a2d921b4c36916d91a76000882e856b0ad454d42bb85762c6a348c00510d91a3e15e85228d1b1f6c5b5468b8fae2daa2fac2a90be91a264a48b6c8d0f25145b6468581fe2d8c35742a580020a92341c94716d91a0615789f68cff0a8c06f436786ce2db21b5c36b16d90db61b68b6c86e30dc45b6436f86de2db233ec2ab0d9119ee150806c805b0a7c016416d82da2d9a25fc2b5097d05a60b48b668cf305245b24145828a2d9233bc14b16c905360a68b648ce70a8c348420f841e2da2108c21116d10a6600382988427084c5b446718e062d92337c70b16c919b63828b648cd30af459d466780122d1a325c7dd16d5135626a8b6e84af095c5b54647854216ba322c7df16d518fe3ec8b6a8c771f545b5462d801214aa1c4ca8509da287a16cc38905b2347c68a86651a2d0b6668282d8828f051c5b2462b8fd6170c319462589722d92311cb67025203dc16f461f96ce03d40b981708bef279443888d08be7108414a45f192f226045bd45c58b8a321a16cc2d91a19169e2d38fd68bdf169c7ea42d385a632ca2d2c5a5198517b601e802b05e917ae757831b1d6117a66f487931bd5179e78089671e050206179808105e9179671382831c49178e6fb8df91bd237ac6ee8bc51ba9178675788df1d61177e4bd8b7a8b9f022c04485c98efe2da22e3c3cb17420f522b0c6150fa912ee3f487d688570bec5c782f6875312a423c43a596da0cc41ef837082df05bc5b3438b92c6257c5bd437988562dba1afcb690432084a176cb6b0242097c12b42e7895e0464242428390222dac141881516d106de0dc81b705290b962ee864e85a312ec5b742cf82421442165c29f0ac103c607886a516c90b1e5b486a90f1a1e0a161c8fd11f20a5a160c3a9074a2de2005c2c707160b0416582d71a860b3c1af82c300160b4417282e71a463494176837919be345c30f8cb086f332dc665837919be345c31d8cc086f333646638cd719da33f46828d0e85870b0c673837901e633e21afc37901e60d7c67e8d11001634921c5c1251ad90b1e6c08d7f071635bc1638d7087170b5c69f83af077e0d960928d6a85af0e2c1b282d91a220b5c1af8cfe86cb348416c8d051a190b6616b8cfb19f20bb41668ce285af0b341618ce8859b0d942e385c905ae0b642e282cc8b930b4c65a45c78b4a33122e2cc830b1632122d6ce33000e38d22d5ce6d000a39ba2d4cf3913de3cea24fc49f1f4e2a247d4449f96ca3e9c24f8fa88b4f3f4c2768fd086ef3fcc15e8ff486eb3fec0048ffc86bf0b0c67683770b4a0b9466442c386ea0b0c169835e8587169466341259ac204946b082c316d61b3c6b1412596ca04946b1420b84162da211fcde9047e37aa2d2ccbf011633022d1cd151a2e19fc33c829c8b433aa475e8ebf1d5e3ac47518bd31d3505ae45888ab14b9059e2b3862e80b72d9c0b3805b02d5167e14e82a90535167616282a48b2f23842cb459b8b7a1d822ccc4ed143e20dc2758b6c8a430fa41ef85210c65165e473829c848309041188a208b2b17e42b385608b2718fc319459181fe022c3bc820a8b1f17dc2fc82968b1b288c60c8a248b0b25045b6457b86560c8414d4579893e00a22b8cb6900ba021c14d45639e023c0c279898316d90cb61a3832c842b08545b444d789ae2dba037c39900de0e7a2afcb650242125c0a4455d8e0e2d92097c12f0d9e2daa2adcb2116f513b62768b6e8ab3194c0a085578cbe0a7218fc2190436087c14d831d063e2de22aac19903360a522a9c7f504e62d922a8c48909262de22a7cb6502322d94074817302990c7e244831f05f515360cd806c8a97027c05182948a9310d421982948a8f122c24a8b788a8b2db44a38c191291050632981410c9d09461288259178e1f822a1c94316d9150610d821280bb082c108805d0a7f087414d453d8cf619f45bd453b94ce298c5308a65053a19d433b8b7a8a733e245348f8a8a6f25fc4c2829c83e307b45ca81f08a6b275c4f18b7a88d71424235422f9bd208bc6f545338b7218ba298c7190e3e2dea297c875052d14b67ec85131fb514a63f887d68a4f2eb40b645258f3a2dea290c5bf16d9147e6ce8db28a3b37a41108dea8a3727944d6451997e6196228bc94b16d9070e09e81c3052d145621484a908f114461288b6a8a1f295c60d8a5a88ab072422a450b8d321a4227fc47917c211f209fc13f02ba195227ecfbb056a3ef222bcb6b0502115a27bc41d09b513ce78083ad1e0511463f8845089df0cd426b44df9da63ba2268cf47055e3d22261cfdd0985133e4f284cd86920f2a265cbd909b1131e3c48b68898b107426a446788ce3f9a261c4671fc911fe23f8b6c897b298c5308b7a8977136c5de84d284a72dac1298bbb049d12e63f885fb0c6112de3c6878884032d9438382010e0912c62fb85ae894f1a7c14e44a189d612360ce84d6890f13ac26b447f86da2f3c1b7446d96ce12bc21b446b833a1372234c97316f5119e7f082bb1fc511963278bfd0ca1118e3f885fb0c5d11865ed83cc88bf180c317445796d606c41274447937a111a22ac1a30e0905c60b88b6688a32dac401844f834a0942101c16504060a72226c8d911b62dea225c62f17fa18b2224c1850539111e4e489d316da0cf41e64245848a0a72112cde9044a37aa221c8cb183e232221fc7f1087d) (ReplayFast.packedGroup 6 0x1a323f1cb69043603d429347df8ede2d9a3eec52b0f0615b415e47db8116193a3eccb7b097a29fc51147d79062211434e47d5900e203c25e47d38282194c09c87828f9f0a0412c46fd8dfa1bdc2c647cd8a2a2d9a3e5c6cd0d960a5a29dc56b05950d2e1a580a10a75044e07181130cfd1f065b4821d010e083a3dcc2ab087115e6014857915122d920a1c14302ca19523dbcaf5107e2882285c6cb0a151b665b6883f0db11ece2df865d0c651ebe30a89b70b7e19743f88632896f2da435484b68f5b0a74217884d11a51ea65138a2510761e96350829c846f289411b8a1e8f4727ec4fe82968f4320d434e479d825a04645b287e9025e19123c4c48f0edd1e1e2e8878f0f0b131c60386ae8ee327ec3b8418382fa060c21c478394ca299c14e4781825a04645b2812f0a511dfe41a85ae82ef2d940bb803d807a0522293cb6904262e7410a443796ce149c21b477989d62dba3bbc0a50e7d1dc641b85ae8edf11ec5da84828be7107c2f9476d84fe0a1c5bc4767855a0a9208bc031014a045c01642c985920a923b1cb6f09d6128426b873b16d11d565b784eb0356135a3a8cb6d09d601d41b444a189422dba3a6c68b0fc206c43a5c80b16d11d265b7850909a606ce0da81b305291d1e0b9817708711d0e0a28baf028d1d060b981770535126e15b849b05e514ee04480710a751cfe019813100591cf630686468e7301f45b64733889a1e54217473193720fdc5b6472d9e1e3c442798ef51dae3b8236ccb6d1366150a362cedd1ded1b0676e8ef08d7f3ad4765430186023a7a35ece8b1d3d16b67458ea48b5716b42d546bb9bde381235ccdef1c151ade1dc8dd88d67370c6ec46259b86377a1c7c38f1b6504960928d8e8bcb35d46c745c5824a36221e0cd751b110e6e1ae86bf1d6d0d7618085e51d410c06180835d07360f0472b430186023a321aec59f06ba1af470e459f8b021aec703458189761ae46f844bb87721adc6ed43b9877218946e243b9871e17146da438f86fa0ee46cf437d824a0e3c6c5412586fa04946bb409f825a2dac08c813309762d92036c2a1013e01cc0d7806c86430cac47288ef0642167a2bfc8170b0113f64f8857e896b2a4c36c4471965e262a1f6cb2f0d650ebe25a8470859b0b341d742eb859a342417584fd1a390df6166837d07da342a2d3c6c10b4d127e24f86c48e4f1b04362471f9f0e3e5238dcf851f291c667b18f748e2f3d8c7b9470f9e4a0f42386ceff1e291c2e77e8f148e133bfc78947079dfa3c4a382ced31dd51c0e76a8ee88dff3aac76046f99d5a3b02378ceab1d851b867568ec28dbb0ef474b42fd9c220bf236bce1305f91b566f38dfa8da737946fd46cf9bce37f2364cdbb1b9d002e0058daa877f002c6d443af9a120df2166c3af059a33921d7cce119ed0dd67f4837486cb3fa47f742d785ae364a1adc2d71b21002e16b800b1b290b661ad8d7885af1b241b283bf075e0b6416b8d408d930d6c6be46c786b635ea1bacfed06e9119e7ef84668b4f3f3c2d346c59f9a169a2f7cfcb0bdd1b0e7e485ee893f3e9424f46c19f46127a2d2cfa10b4916a67cf85a487b33e6c1ec43d19e6e0f421e1cf350785134679984d10b523d02268c4d11e9d1afe74e85e586023a221dece5d07790eee72d83ba874339641d045ab9caa0e6a180c3c10bca16ac72983011cc516ae2d58e708bcb39ec73e42fd9c460bf21c1ce2107050d8e70f83628b5b386c1ae43c18d7a0f042d68e190bca38a22d6c5ad1c6d1af670186bb9bda1ae66eb86b79b8218966d885c59b360ee66c3838f824a35ca1becd1b05d5049627e812507720e3c69c8d1906f904960928d6489fb341c1f6cce119e90b4e63a82d286ef31cc169437587da0dd41bb8ff886eb0dd480043ed87da13f41bb8ff689fb0dd47ff449f89fa3ee424f8fae89fb13f47e145a58b4a3edc24f8fac8b4b13f47e043d987b23ed424f8faa87b313f47df43d187a216a47a243d189a23d4a1e1c3c30b523d0a1e1c4d11ea10ef61de83c3060239aa1e1c5ab1cf10ef673d8e8487770eec1de83011cd10ef62d58e76877739ec74143a187420eec1808e66877716ac73a43a19cf63a021cdc39b07420c0473243a18b5639ca1cdce7b1cfd0bf617e839b0bca38c21cdc5ad1c7d0e0e1ec83830bca38ba1c1c5ad1c790d8e1e883630bca38b21b1c5ad1c750d761e1835d0bca38aa1aec5ad1c710d6e1ad83bd05b234f41d0435b824a35a2175c2eb07760e6c1c18d3a85d704946b342d386c61694169835d05d60d6c2e245df9f622a447d9431f843a0c7a132c26104be09940b38b6480bb01745b443ff96de14241ff4037806600d401b862481bf0a8c09480f701bd16d67808f030ac6177a2d7c00110f2214c417459d854216d42d74595854201c4036454d8002167227bcb6f09ce13da2a0c29f0b29142e151850a8a7b0a84044806c8a770a842a6453396d203d42a0452b94c2298c29e853a8a470a84039833700d9133e3008532896327bc26744ab854212c21a9cb6f06a61032186c005061910b62168b6e880b186c3958308801312ac00484050a550af63188bf70c6d09565b58511176609520a5c3e5057a124c291414996ca05245d3814a88ab11545b2409d8552027226cc4d916dd134e2698b6e89b7136c5b746b58f0e2da2358c78316d11abe3c28b688d5b))) (q (ReplayFast.packedGroup 6 0x24242ed8646947300cc17945e39bf2178c6e98ddc946f095c5cf824e946b1e0c52d4a338ace0b2a518c9110d060a72517c731137a0be2514cde90f4e37aa0c9c2f717960bd20c7c18f03262de250dc3f116f117b604085ed053528667878f911e423e041e18a1793a63dba509c4af05bd1fb63f68a810cd11ce64d98739142528565e5836c8c3b16fc14e461b8c3a186c14b4a138e6226cc1b64a11873e2f441ce4a0f96da0dc45cb836a8a532dac3e58528855f0abc5bd4a0d90161722504c7eb0b8618ba501cb65092e280a503ca211806289a502c00307660a6a501c03f028d280642a869c93f3038c13781ea93ef0fd440c49f5857220dc1b4487590ea1e8221fc573087d27ce346828302e127c6078867693db0db41b88075055a0a52432ce9b1d723aec2f08e870d79183e307886493c72dbc0d8840c832b27241fb8b6d06620f520c6cd971b3206340ca829a8aaf19742ab49df8ca62fe432b49db85660bea291c0890a452766544847c898b2dbc27384c493072dbc4ec8435130615224eccb6f09d6136426d81a90685260e1a1875493033414079453b8c221b342c4853a86cf2db41b38bd506d1252e5b68335116f13ac1b448ad85560a72387cb6d12961a1a2efc5df1302260c75f8ed11d7222da363c5df1159169e2ef85a68b57260438743d98bbe0f62268c98109a10dde1bb86c68b0322fc2d543a1917e0e82169c37705a6160470543bb917e0eea36ec8bf0db90d6e1bb835a85b30ddc16c412585a60ddc09242d786ee0b5a1aec377117e0b4c1ae430185a60ddc45f83008d6f0ddc16986b689770ddc16984ba87370b4c1bb88bf07363b2a2e2c2d306ee17122cfc37705a6167a4ebc2d306ee1604702438f86ee0b4c1c7437d86ee0b4c1be40f386ee0b4c07943b986ee0b4c1dc8dde8d93002c36447278bbe1c9a24fc5df093d16962ef85a48b53177c2d4471993061c6238bc9830e2d0f0e4c083c287a3260479383d093ab260c7af49d393063d82095c6010c0a0a5a093c12702560a5207ec0fd042504d609a813705291eae28e8df68f4f1eac3d3829c93a30a743c1884d14b1273e548847881f312a407c82de8d4b2d943528c030ab905a60b48bb502e111fe5b68331087211fa4e5ceaf06423ac23a2c7370e8a20a24e3c4af026211e24a7c9b7129d27066f4823d1bd512365b78509091926e668b86651a2926d666e85ff19bd24365b68ed909e624324d7cb6b025a0a0412b49ab96ca159c4b9c7fd0cd9160e7c489731f150c5e16983771b0a0e3a18ac315062e2de22b2c9dd135908762c18565059507ce03b821d03e526963568c0b0b910b364058737059926362878857097a2a3c529498b814e098412a497b87ce118623083ce877f20dc50f400b86ee0efc4c58d83130e25ec005498b86b6002a4c3c8ff1add260e7aa89ff1ead0dde69a80f11a6d0b4e4c182d30aea0dda4c1cb6506ee010c16949819e560fdc794497b85b20b5a4bcc60f0bae191a4bbc0ef028d25ce53d8a79053925c61fe83d692df0f8c1eb488f911e2da24b4c0310059259e32a81090c9d258e03f85c306dd220e32f856f1106257e5fa863092b719843318b7a92ab19742e8865890872db4421894f8b86150a4a5cbf70a2d252603f85c308fd251e14e85870ab1012632e85d10ca900be01780490059251625484848957175c25543f787ee273c5b649438b0e24da4a0c035005924de2ee84649257214c14b4921892211ea48fc4010b8d22de7678ee71df222da45dcb6b050222ea48ccd9703123662488cde90f3637aa487cd850781243677082eb9dea3c2a166c5d70b9103ce16680f305d5242e03c8740920f3a3c75149039b2e1c546cc49019f1229ec7c548ff9b2e05ec6cc48fb9e020edc78148f59eda3df2475cdbf1b8d1e7e27484dc8d0737a43cf8dea8a6f3c0429b8f0282bf06840af868291bf1abc0ff85c8835f145c0b18542835b06b40d782948d271a4c33948b78e1a1cb43878f210e2e0f0c45b478b8f16237a40bcb690f1a205a425c29d082a212c4ae48e7825e2d9246fc79116f5235677c8f0e917f393c15c8e50917704b412748b9809a045a088c66d022219ba45bc71b1ec222b4459cf6f11633e047c848ad8e4e16a423386c306ca130c1ba48ab8d4619c2453c10d02721942451c78f0539226e1428b789133371c6ee48978952217a44ac5c11299223e3c785d50d5d22262db8646910f287c1028a26910715bc32f8634910319742e9865490db2dbc0d2886b89d61352434c49105cd219e5b6883f15ea150a432c5d90c8d218e4e4857310c3170c3fe862e90bf04b423c485d825a216e2578478908b222c4498a26908304e408e8630907323b44748b7a906719742de8632905f1e0c3d4482d892e2d943518a89144920ae3c38b688a430f9c32e85209053134c2848b68904f02840528294904b1fa43e587e090472a4423e42b990860ae45b64821936226fc25e481f952212bc464481d907216ba40dca250f06043c08f86709033125c01f82f28423083c5d68210902f1aa435a48158116193a408c17306411ffe548847c8ff720f450e479993fe1f7a399cb6f0a120b42068c42f0f321cca067c0d1019e2de23fccb6f0a1212822c9c5b90b2612aa3facb6f09da067426b47f38c763024346465b8ba2197432d47ef8ad20b2a3f2c55304be) (q (ReplayFast.packedGroup 6 0x378c2f1418385060924346417f830605fc160423d8c662fc431b422d8f2608b45b44239847a08e414d46d5834a1b523d5cdad033e36ba39dc4970edd069e5b48dd51bc21eaa0cfc1a716d61cec0cf8b68965b2dbc1a4850916de2cb42694b5581fe149a3cfc5090f3d2d4e50b8f8096a321e443d8296969f039c070878294730fd451c4b4d94ca289a5a5c6bd16931aec2c040438aea010c5b2406d81120cdc0364b47808618ba2f9c5f3026a11ea5a2ca65140d08a66f482291bd52d0e6df851d1b8e25ca5a0c0ef04de07ca59fc49908f92cf620e87888d3b0a5c522869c96770fdc1ea4b39936a34144dc837c930326d44c04adf9b92377456f44ef8a1213ba59bc9d51d4d2cd65b689c90b861612273c4e7083a13145e084da9667142419a84a096630a54597c08907311e7e20e83490f3d2cb65f184d696571ca439582969653107436a4b2596da1614612868696472db44d98516963f17744ae4b1d9006100457b4b1b82422c6624b847c819f033c3294b17825a1f3a52dca59183a296a58ac0f101de287a589c12902620d52588c3dd079d0b3e5b5825f16d606941674a4187b62902456c3b312fe22b22bdceaf0af63ac2582cebd0b423abc7588ae11d1e23945148b0386c637cc7044ad39d5e2afe1998eb08f2b1e5433e430386060bda1c1c19704ad0c162c58305119101561b4805506e10d8e569836285fb2b4c3678de305fa37dc36e8e0d0dfe0e0c26f89d50e0e3a9c2d58ebd0e363b4455f86c68b032b4c2c04b0195a60e0a36bcad30dad2bfe56982fc86bb2b4c1ae430195a60c021cdcad3073529362fe8a4c915b22b414d42bf857e0a921cfc39f073a27bc42c88d295f32dac140824e92170dc41b682b312150826104820705bd2bde1ef833107ad2bae12f87ce916727242b9862e89ff12bc27f47039d1e3aa42d086e11da21c0c77287071df216ac787871b153e22cc3634ae98bce3bb2475cdf70bc617a44754ae78a121aac5b44ae58932123c2c64ae3892e048423d471d9b2e1c746cc4ae19d5e23bc7584adf8a3a37ca538c499091e2872337c11114e219ba56ec4e50d1d294e5298c2d14a9106620c8b6c95b7001414e461d8506095a20cc61d08312a665b6896115312b6610f821916f12b5e07f821294370fec50d4ad58d5619ca49bc93717de1eca569ce1704e6385216bc2d71b0a36321a6cec7069a3b12301c60306112b46351883f159f2874566cc2d143d1fee57a878f0f1a1e0c3fd829c9597299c5b687830b7e1062031c1eb00c607b20f4c07d04de07ac5dc81e89593162414b4ac78bba259a562cb6f068621aa323ca21182e2892306c60d0c220a5a0bcc17902ea2de204ec5b90c8d015e4f789dd07a901464d383cc808f014402b804701392b0e096825895830f7c15b8028957f3b947c88ef91f023c3c54f8a16947b0cc42008a3c957b35c42f28b651b42368c47f8d8307812aee58486668f9f065c3e74ab9901617ec32a4ab785060a043574ab58bf61f82559cf0b1e1a179c77686c092d72dac130854b0a2111a64b58468956301f40f54a99907a1c3a520c3e516f128f61ef83d4926f16fc32e86348b4b3e3c2d2418793d224da0bfc17f030e10e24e9cde9047237aa45fcb6d06de2e6c1b846d596de13a426c46cf8daa1b3c6f48deb1bc237545e28dd290231524269415d8c62057431747d5834a0962134ca1f04d2288a3c3c139021a195a38ccb690f0e10c421780d10d521ad45208a3d088519de3518b6501e21a8440886768e2f1f543e9425184a21a2a1e8c3d10e310e861e8871686c70d8c1d0435b86b6369216bc2d71b4d1c664e9871889a3274c7b843bd89a23c1c78f43bb877622fc1de8e98952b0eec74a49d587763a4a268c4d113a90f0e79183c2900702a454c427384e6200c5b24a5181ba2a52424c84914a12a9e13080a7025a1f3a484c9c9154d03e609480f8905b17ec40386610ca520764fd881c8f9b04bc3e64829891e20b2397cb6f0e5e1c84414477f8e5616ec39e460f93f61dfa2a6c9090c1d0cce472857b11de22b2158c41f06660ac42a64a37946e2daa0b4c16916cd16ce39285b30b9a191a166c2cd16d11fce3f98b6a8d2f1ca434b86cb0ce5172e39585cb0b661cf23b8c8f90ee12abe27684d68bcb0ddc2f249a5934a2da2556c09b16f12aae5b7854909a92aa634c8b64954f170c5514aa58a920a92551c83f15ea2532550c48f08f52a7e79083c2953b01340164a9b84c6096c5bc4a9981560a5254bc5730aea0bca54ac7830d422882549c69b0ce5109e532884f14ad10962128427052916ae2d5871695170c941948b78950f0df41c7851f11fe360a023c047009e07ba53dc87910f629ca53ccf0b14ef275478e84d08a63365c2988d98842308445b4405780aa01640f7405180a2015c0f74a758c662fbc31a4a738e6e1cd414b4a71842e0a72537caf10cd1154e5b5855314db18fc608868a94d7202c31f43299d5e0ca47584a518f4620c434e43259d620c9475748779d5e2f4c758452f90ee14ba26ccb6f09aa2f7426c4a1396ce04b45094a4f93ca193a526c9e5149726dc4d6460b8c16337c68280f29477180c2db872514752926041829a948f2da46e985e912e737746f9494f96ca15cc4b948b393a622ca117c94f16d90896117822516f114fe10d853e948b241448482969477) (ReplayFast.packedGroup 6 0xe6e4dc839a87330e6452c409d813a0a5a644c82b102e0a7263dc95b04792e662f48dd4929b31ec2c0423b909a2e6411d823112992ff64268bfc950f33cc6b88b651a0a26e454347a58f4a1632112c581044a1aea643c0eb01c2039c4e8456190161582642c4d11f01320e2008c1299030bcc63fc0430c5d31f657e895a98f7311435d4c79836213ba60bc723182d31de7578eb115c22e3a63ac58713bd31ce7c083c3142d043e087862e98bf2d9c6c288ff097521de6b88b6516ce361447f8c5e90cb2e2c43b886498e33a8c6334c6f96ba14746f943b595fe1b7461943b19e023c0c1d883b516f11b5636a8b6e97672dbc2828bb286bf2a7c5e08f0e865b2da413f835e831f3834580403d96ca063c01e89ea859302ac19682c8915b1c843f5868c876f0edc4564519978a155c28c4a4987ca3072015c02b149131b66d08b8685930b244014b31865a2cc2635c4e109b92cbe1a88b2e8e4b16ec3924c6983ce36fa633ceb9171516762e6859c98cb0c9c3c14c638b0e232a630cad904210c7618e8ad898bf0f0428f4c5d835206ac14a404f809e01645084c5b8692247a62cc73316d1315e4ea836306991c96392897886131c94184418f9e023c0c4f583b50762063a62ac73709551e363548a670d421e3433e4abf9d4e1b8426f8e871dda3a3c1a68ea31e023c0c2ef8985157e3aba629c6b906992afe75386e109be3a1c7768e8f069a3a8c47d8abf0bbd31464e98911189f3bb44e58a0518633af43838b850b563b9438d8ef918612e9e0f68ba703dd313628f8dc89897022c1084c4994822e42623cd0513720ee2622c51f0d652f067808f0311f622b2178c2f105de19e22f7c5d11781130e2f784c296972d2c35f4c438d761604620c6bd15a61afa61fce911d4522b64c288ac987b3c2c61dcea31dea30e675c8b8b1dc130de3c18a58986b08e40028a3098673bb46f088eb1c1a2c044ea8ddd1be61be47538e091d7a0d8c5c28e8f0e0a3a8c2ef4b5d9b922d72618ca190d8d30be00285a298570d8c6e48e0916bb374c5238ddd16b930a67048362984f33cc68289b90d6d0b1616282a48e071fac3814c2589f2307e27084d6983b09c456e4c1b878a0bca5c8c2fb17220be20c6cd7116ca3c2c55988fb07661afc0c686bd0b3f167c2c04c1987420f0c458c71b142e22c4363439990b20e62534cf8914d23e2a4dacee31dea2acc4da8f0a982f1aac5494c158c1a0a5c2c482ca98270d241f380a707ad09d613a83fb15b9303e14b877f8bb21dfa5c6cb8d0bd61afa605c6bd0d7d2ff64728b9897f70f9c1794b1187fa2c425edcb6f067a139a116cde9045a37aa1e7cbd517b60f3a2b8c7e30ae12fe675788391d612fde2b6865f05792fd61f9829c97e30a045b44bd7969a2f5a5f7c95b05792fb654d825897d7213447288ca881b0d242064be984fa096c12b4be78aae0af22c2c83f0b09176e39b85da97c32bec5bd4bdf8a1208425ecc19f03621a2a5e3cc07178d2f5e5e38bc4821f043c319405d80de01725eac3f7136e0f325e9c9b70c5d176e2ed809c97a327bc5e24bcf882a16fc2a24bcd827a0a5a1e7c3f7136e0f3a433c5c310cd2f2e0ad814897932dac0cb89ae93d723ec14d83b39e020ecc781466793d6199a5e3c0e101ce2eea5e2c049128d2f0e0708946940b3c0478188fb140a14da5a6c0dd01ca2eea255c5b909552a6641e8b4c88332a6420c4bc181ce03942ab865917e6012211ccde9047237aa5dfcbfb0cb12eee3c18a5d0a1e21345dcc6a905392ece1a482d0975720dc5954ba98d52143a435cb6f067a21aa5d2c2a905392e8e198832e96e708f45b98632974316244ef4b7f96fe0a725cfcb8d0d7d0abe1578b78973b3c041d88f029737181c2b4862e9733233c5f988d2972f15bc14e47ef8b121fba5cac725095508be41b822e971f239414e409194822de417d809107ad2ab65208970936b13cc76b48e38f1e1e343c588e3053902e605c88188d871b0c261409b8136290417d409b813626d204ac2f305ee025455649b594822de404883d48f570d2448f47038b86218c2bb81468a5b0f7c17943018f5626d46798d0513720c021a6c34d0a5a1c0a543c7ab136a2a1a17ec34d0a5a0bf22efc34d0a5a177a18bc7ab136a0c5a363c52d0d8d1afe1a686be85a726d43d582d28e0b0d3438244df869a137a092c9b502492e364da87ab06011ade4da87ab0d6d12ee4da87ab09750e6e4da834d0f560e6a2e2c9b50b89167e4da87ab0b3d275e4da87ab13ad0e3e4da87ab071d0df64da837c81e726d4079451f8f56147a1dcc7ab136a0ee2364c7ab0d91002e3d5800b1b763742233c52d08cd130e29684c297170d347674b898f5636e25c3c7ab1b6d2e161a68ed0970729045bc83fd07a90536135817502992d1e2bb8b4705f515de4e485770c5d219e4e4886696ff21345bf87ac9703170c3f58b75021e18ba5bfcbf3119d2dd63f5862b16ea0af25bec5190ca92dde5b784db178213525a3c3f7168d228e3c688a296eb010c5b9c3f705e52dc62fd89e91102251a5b1c3e710310d763d5834d136a0d7435f8b5707352d8628e8dd296bf001c5bc4b5d9bea36fc3594b5b8f5626d42e2851f130e0e3a11ac23516f11ae635c8362880f101c3164b598bae2d42591c83f16452d5e43b8e9a8a5b14b47ec8b0f1fb514b62968b688f27)))) (q (q (ReplayFast.packedGroup 6 0x10d40c68b65092e055401f8819017202fc33c8ca9091a0fe44b4815b16cd05564db83070c1206341f8846508ee2d9424b8a09008605540c68b65092e26dc3048b810fd6170c2328be513fe2bd4548872106160e6a0aac50916ce051e0ce814902aa05641098c9d03aa051a1f8ca9108ca27fc5f28b6916ce0c2c0c68307095a1c8423b843515ea2d9424b85c30fd618244db839b170200fc40c80b907f602fc1f88a030cf2056c0bc873f09c213e40e288728737228c3b086a10d360a742d98b5086172f1c643430788ca10d42198b6516d6200c16743038a12125c181830b060e0e6a2a7c5ab0e5a3232232cb650e762d9a1dbc80315d50e6e59780350a910636661841d1eca11dc6608cbf1ae20b6416b800b1b7e372c3678f9916ca125c7438a911f8e0e6c7768c631d362d9c47f81770a9e14745538ed71b0a36346368dc71bc6178c4c0887718de18940c68aa71dae3f1c20e8f65086a10cc4ff85391eee2d9474383b710062baa1dbcdff08ce063c4ea8c511e2e26a44cc880b17ae1dec3be8c870a32119453388b514b1063636e8b011baa27543598ea70d721b8474784df0b423a8c5c48b631df233cc3868d051372167c35e8b8b1dc21cb477a83a111620f0c785818d1e023c0c57083b68a9f330c23b8b65092e2d9c0bb84ad094623fc65f8cc10736318c74d8eed1f8e10747b28435086627fc29c8d7105b20b5c0058dbf1b961b3c7cc8e8715222da46e98de11b0a363463688eb0dba33246ff818f13aa3a9c3708caf1e2e2d8c4d4899914f6269c679898110ee31bc6148e8f0b423a8c3828d05101626e44eb87e517ae1af42a78c07171627ac6438c250e0e2f1477c89110e5a0d741d089b519970f0c4584caf9d0e35c416c82d71b7e372c6f088eb031e275400586cf0dba3a9c3708dc71bba3bb47b28f7718a23b5c279898110ee31bc3598c291d1e168475187050bbe1c1c7578eb115c216ac4728a3111622d2454f86bd1e1e2e2c6574cc996ca125c0d2825f093a0d244018b3304b209f40484cc79016121c28985fb17ad331640184b098a33a9c37084df157e30a46288df296b32d645274c63895e2d9a1cdccc3083a10d42198cc11ae20b6416b800b1b7e372c3678f9916ca3a1c2f38c6316d237540ce851d1bc237dc36e8cc51d36331c6ff818f13aa3a9c3708b6711fe36146c68c6d168630a474785a11d461c145b18cf3130221dc3598b490d7a2e2c612870907363b5c2848cb887372da428e8dd51f8e3d947708efb1e1e0e8445883c31e161b14682839a998f2d945b3880315d533162578b6698c7330442b8cc313fe32fc5488b0b169a2d9c25788a793d21774405895d082a229c6314487866a121a661cb650e762d9a660c4a916cd32fe5b28b6b059e2b8c219843510051ad606886b4948f291c6144569939215a4504445b88b6114c2694cbd81e60f0265dcebd171132d61a48cb486f30d541bc4cb9867a121a638cc711dc131260068fc7069a0fe43aa8ed6863b13ac03e81ee843f087c18e8c48996f3f1c61287090b561c6c3638f911f02285c54f8f0f1df63b841a487f91dad306677d86c5183131ce3638f0b18e63e4265ac50509a532ce6338b8b15c21af45148b48996304546474caf984a3be2656cb0b10ae294a637cdbf1b8e18946374ca996ca09bc0f38a02970b3bec78741919b2e06446cc43239b7e12ec5a48b6113ad0c7656c83230639176e30085da846b37a46f5823f0469242e20084cc90e70fe426b484996da0fd44854195937a06523f7c8730bf21fba36bc0d301ae21221ddc6d707752bfe57f83ba8dbb1b5c36e446795fe1b721b2c46706c91c165c28704984b2e147734b89970a3b921adc35b17110b5e16b8b889603383c5804b879b462e1a289cb0f0a262da260bcca916d10e7e508839e902320445b7474d833e1d322b0c56116d52cce6128b6e829b05345b244e789ce2dba553cb3316dd13be2778b6e8f3f06743cf4a5181ca29420cbc197154d09e61398278915b22b45b5472591fa1c92524c9fd182d127624e8a48972b16dc5ca486790ce2db20c1c617030514ee439853a81f303e45b34b998e6a27f4355850a95bf2e645ae49b5936a243235dcadf16b9160635d8580995726cc2b24ca99baa069c56f8c579c1a38245808c5698333c3c7858c1883d313ac0f44a0d96d217745064ca794ce1a9c52d4ca589d21352651c52b0f0616fc11e4ca19016259a5b8c9e90bba155c55c4b0d90162dc2537c9cd14dd164652d8a5d161a164264ccfc719312bae08a8aea93af275c2c04c9f8fee1f9c25e41a383461a843424c9d96d206740e78212971f2e3c5ce4b47968e0bda64dcdf30d710f4e19e83d297332e6456f43e987d20bcc01a835517a9326677d8c98863b0c7429f4c999e1e2a7c1e88b2d11612e7620a8783173a0a7264bc5090fe90d8e19e832e85a70b4c1b1472396d21aac39186b0884b13a421284d487072dac12f8382992b177458580490caa259c3c18a5b14ba1aa44278556992714242b84c9182060a5a647cb6b04be069412b45f58ba617d25dfc557177e1562646ca9f11633ddc7b2853911611a264b286889917147c31246bb8d6e147435d4b9d909e20f434842eb85d60f0a5afcb9d16be16d255ecabd170d2e2e75d8b8a915b17ec40588ac98e33a3c6384b99973237ca1e9c3df07a5) (q (ReplayFast.packedGroup 6 0x1cca180cb6709523e642578b650232001c5488b69038a11944ff841d06020cf44f2880b18aa0c2c304860f10e226cc41f89ad164e2c845eb8bc50a262bf45338763130611ac14f893f052e1a542c68ad514fa1ed463d4301883a3d945b489ff06163f1c3048b6511fe35c44c085e518da36fc6e38dd305b20b5c6e68de30bc6002c367860f10e2178474d883f1dae11247768349150e27945268c5510162d743598b2716422f5c5e28b010a262bf44888a6707761ae437f8a9509be3a9c75e8b891df21c342358aaf034a37fc5a48e911d46319c3968d8507420c0445886bf0afd0c1e61e83c2841f29f45308a26831b21c44d9883f13ba215c65588d3164e2c8446c88dd031a296452e8423060e2bec107844d085e1f9c65381f50c8e1634557889106aa133c14f869c87072dac14083828aff26d41e1446b944e191c53e869512b62e8414b446593ca2a440038b67095e12a45b48b65023207141a482d10a26182443889b3135a2c9c5908c55101617bc5eb87a30b121fbc40f84310f92290c35a444990e226cc41f89dd10ae083c65688d30d5210ba0e2cb6b059e02a40558549092e11ea0dfc1c5037e1c0a1fdc9110b450fc654a8ea687d33c341e1439b92ca22521bacb2713ce2aea1b2cb6b014e0b3a18fc7a310ea0a5a183c42319710c161d08cca843f147435c8a870d65083e2df8688831b327c651415989d60cd4235414789da136205cc1a5090d001e5b28b63031a02e45b284971522001c57a85c30fd605641078b670bf62dd45a3865f0cba2ff414e86a106062da428484ad094611dc5b28497093a087c0ce8147042200d4044854886071c844518760841f2d9439d8b6682b312bc5b34007800e3c5c6b88cf3130217947cc8e8705b20b5c0058b651b7e372c36781591dda083c2198be5086a10747b28d05150e2ce44dc8b871b8e31bc6f185e316021b744ea83050606147474d8ea70dc22d9c6c288ff076e12ec6ff86b916923a3c35e85ad0b422e2c3828c251df21c3439685ab153e22c47e343059d0e35c416c82d71b7e372c67989810bca0564003820f16722e1c6e38de30bc62a1c6378b0113aa26e45f285391a0a10747b28f171f322d945b48dd316ce361425788ff05a63a6c1828ed706c605546ff8fc7195d0c167438d7105b20b5c0058dcb0d9e33cc4c085e516722e1c6e38de30bc61b7474d85391eee3c5c55f8fc6841f2d9439d8b6682b335c416c82d71b7e372c0038b6519e626042f2818d1f323a1c0ac843317ca10d410783051d362d9c6c2887711fe0edc6368dff1b8e31bc6f185e3160230a44ea8d7105b20b5c0058dbf1b961b3c5b28433086a0edc6ff84671d4e1b8474785a10e0a3a8c47f8539083a3d947bb85e71e2e34144dc83230d7a2e2c65b4305895e2d9a107c85715222da46568b0b16ce1aa425788a682b32d9439d8b66812b1a543394007831a2d9424b8a910c1226dc10789ff17ca11dc00385c30fd62dd45048b81012a0c1457a87210616228c3b08aa702b10c162848043028e2d9a04acb65041e063430480070fd6170c24b89b71412010c1798b8116ea2bd45f289ff15222da4390830b11461d84350829d030a0f7c2a24007841e001c04a8007060a063410789ff17ca2a9c76b8fc715220c2c5b283031d363bb46b882d905ae002c6df8dcb0d9e10747b28477086a10cc3048cf3130217947cc84971d0e2d9c47f83b702ee31b46c288771bfe371c6828c6f08ce30a46f185e313ca26e44058b01152a3a3c1918bc51d4e168475186bd05561b843828b89171627ac3838ef91dc21cb4183409596ca06742848477092e12741a48b3316ce128c256821f042202242a48035029205d404a43079dea0e847858cca800f083c23b8b65092e001c01a8149183600b40ad8b66800f02e40c6820f13fe2f941828b690a92182421a83f9060e3a6c0d58d7105b20b5c6df8dcb1ba63784548830b1dda002c367841d1eca11dc4c085e51f322d9424b8e871f8e2ccc24e8b6711fe12b40bb8c6d11d62a1c36e89e5149a202c3598c6f198e2c9c5908bd7178a2c0476b8afd055624444ea89eb0d723a9c74786e10b423a8c26f8b890e0e3be478783a111620f0c7858ef51dc2319c7578eb11516001c41c4307895e2d9a182c20f08ee02e45b284971522277442b8307006a0bdc60d830500590c1e5b2849d041e15240d58307095e2d9a183c30717ca215c4ff818d15222c2c5a688a6860f2da4284808916ce128c2568211043f086410f420f96ca1cec5b341d589da13520c6cb6516d6055416741598a8a1a842244155815202ac2a48ae282030d941ba40bf92b618ca05cc46517ca14e420e8f651eee10d421989ff031a2bd47cc8b65092e3a1c6b882d905ae002c7e3830701723c5c5b18cf3130217940808b6501722d8c0c6830708ca2f9421a89ff092e2a4442b8b67095a02fc1fb83e917220bcc0148617006a2dd42a4865f0cba011401d8b8f0f06296c52e849d01fe1aa4211820f063e2da205fc5c315ea17ec5048b81017d04067768c630bf63a6c5438b3916ea19745c3865f1b9a37243678de30bc61b7408083e9100637fc0c789d51d4e1b845b38d8511fe311c56f8b0518521c147478abf1d463b5c2ef893914a231da080c5c315ea282405fc04302020d04179857f07be21fc2a1883710f902e61f8846508ee) (ReplayFast.packedGroup 6 0x6ac6ff854918a200d42968ed681372ccc04d80c9029a05d411a80e9029200f401a8549047e2c3c5a68bd713963314101423f96ca23fc6b889810bca31b45b48dd305b20b5c6e68de111d62c044ea800b0d9e1b742548f7709ae31240f38dbf047d080e6ff8c32817b01947438d7105b20b5c0058b6516ce23fc5b18cf3130217946368dcd0d9e2da46e98de111d61b743da8a91095212bc39d89ff06163e645b7849d1eca001c1ac8e9b095a2ed43bd88f1132e268c7e38eed1a0a2a1c40589b90d762f145eb8d8516020aac4888b0f184e275401e86b91d4e3a3c3708ea30b421c14383820316ca00d40a48c1b0179080e2a4898303563b5c59984d717123be478783a111620f0c7858ef51dc2319c5c58a8b0d7a0534634859e817b056c01640658f6a2dbc0038b670ef612a45b48a910fca27fc1858065195a1aa45b8406596ca23fc6b880bd130217946368b691ba60b6416b8dcd1bc223ac00586cf152212a425787e513fe3e6441f85e10a720d6474d8f77095a128c5da8eed00ca2da454884a90fca2ed44d1899711fa23e44ff883f06b2080c4d18997134227fc41f8b65033e06940d58549053e00d4161814910160dd42b0817b0d1a06f43fb830b17ae2f146038afd14ce19f4511876b14fa1f22032ca87101617ec35d8b0107761bfc0328b3306162d9424e8b83029a05d413580f105e20f544f78bd117ae299c5878a2109da135a101c30b10160dd45eb8bc515fa2c3c53384d709da11ac5408a26817b0d643f284350866209c5da84490a9206ac2ca8b65152212a45b489ff061620fc2568b33096202f45b4880b011606ac1ac88f91346173c40a865512ce301c587858909ae29cc27684c702ca080c3f340bd879a2c441f58179017a05223f3c78314411f9639d8b648b9f23e44cb89a3101620542c48a7305861aac2e747c992b619523dacb6f167a2d9a2d1c9c90b451eb639d897b086610d441346278b120b2c31389de8a9f3d947768ef90e1a153a3bdcb6516ce2dbc5b58115034a097c0aa85108e7f308c59a47039d7a1c1235fccf31a0a309c4dc86888d6b17fc2f74689969217a419146738bc23a1a307c83f113d172612580ab102116ce5b2826f1405168e5cd82c28aff2384471451b9802192a1eec0db0a6d08ee1378976837f3a3c61d418d87ba25c2046c3a11dea1c6c6394007800e06345b38f990a362d9421984350afe0edc6ff8d7105b20b5c00588ff011a33cc4c085e518da37343678365083a3d944ff84a90a7212bc2f08f771d363c5c41f8a910a120d243fa8d05150e08ec4dc8dc918de378c2f18b0118520eec54a86ff1d4e3af438281bf1dda179c6c283231d223a8c6338cb6837f12bc2f08e9b1ae20b6416b8b6511fe023467989810bca31b46e68433086a2a1c6e48de30bc6002c3678a91107e27fc1b284a9083a15fc1a485090fea08ec6378b0107761bfc1db8dff18522a547538ebd0e0a36fc4dc8d05033a3d9425684a3037e361425d457f96d22d941b289ff09522a4440585fb0afe0c04776457f811a10cc21a8a871ba62a4425784a913fe10745b283650afe20fc57a823a8aff36fc35985e11d3623fc6b889810bca31b45b482d905ae37346f088eb00161b3c5ae8b0107761bfc682830b1eca11cc29c8f77095a128c08c8065047e2a547538ebd0e0a06fa180c9e9192906fe1a485390bc23ddc599849d170606fc1358dff100609f4561423f96ca23fc6b88d85060106fe78b8fc71666177c5c18ea301923a4411a8b4880cb2d941b285fb150e0d2420e8f651e2e06940d581bf1bfe15247e38dbf18521acc54a8ea71d7a1c142ef8ea31d222d2424e80351bd208fc0a48065170502365b28473086a10cc2568119104e11242a481ab104e11241aa83cd0b8e02341f58b65166605e405e81488a372d9c39d8b64847717ec4e48a510b861fac4418a090f660a74417888504750d9621a843306c911962eb864e87f73f1c5bb84e911610d965b58803059d0c066e98cf313020f0428f86b316d21ae41fd82d2831b001c5b3818d06020d942198435104e11cc5b2811908920d2c2a44365886a10cc4138349152212a44ff8b69061611cc20e860f16ca04641b2861513ca202c2248549054206ac2ca808b102a259c32a858914e60a5c35585c9098e2c3c0a18203155e1e0c323444996ca00c45e589688847185428d4383885e1eb42c38430860f3c2c1e1430196ca1cec5b341c5866a21b20c6c00716ce12bc4388b65023226cc41f8a91031a2bd448481c50bfa0c044ff8433086a1074528821f0c5628240c2856f085e2dfa180c15910cd0716003818d12122bd45b384a9136620fc5488b6908ca27fc20e8a5106160714304862b141206145cb41c596ca04640e2421f96d6200c22b418d96ce3e64003830108460d243fc883f095227fc20e8a91095e2d9408c85fd033a0e0c21a818d0a120d243fa820f1dda3a6c2f08d7105b20b5c47f89810bca31b46e68dbf1b8e378c2f1800b0d9e10cc1db8dff031e0eec37f8f650a3a21c425684a31dae087c08c85fd070627fc20e850906921fd436c85b90c1e20fc185830713362c9c590880b17ae2f1457e8a6708d50c1e4388a4c843f137c6ea8b43043e293454a8b2716423a9c7e3848d16663af42728b8916be3be454387071e1e1acc1d08b4911623a4418344238692))) (q (q (ReplayFast.packedGroup 6 0x305c614884318dd1f2648d891d140d1bee14186448c4f1fc45fb87831bfe26e467985391eca3ddc7e387c9094e163477684ed15ea24b448e892f0c4e1bec6df88b31e063b5c6b7848d1b8e3a1c18b8de30bc6119c5ae818f185227547cc834c8f93190c34c87f10bf62fdc3e4858d124a24dc3c146438fe217ec5fb84090ace0af432e87830c4e281c494892308c5189e496892508c508ae57a89d684033c5c11582e71ade10041a4891f121628f41ea898119e6185c1fb87e50fe22fdc49b82e71ade0b6416b800b1b9a1b3c4dc87f107b60f941fb8ed70c2e0d2425787851f8e1ccc31387d905a2190c5b48dd31eee3d9428084ed18aa378429c87b511d6129c3d18f9910ba120c23c85671bfe122417789090402063c11a8e871b7e341429b84190776275418b8eed0d661aec6294a0d96d229cc5064a4d8a4227bc1ea4a438bf61fc410089e686b317745b4422b84560d6425787d884570d6448f890b0c2e1fc45fb840107aa0fdc49b8583137233cc25787b51eca26041bb82d700161e147e38f170e66189c3218b691ba63ddc27684eb10163b5c1738d6f0fca37343678de111d6129c1158f9910ba120c6ff864505de063c5398e870b1234141dd89d50ace0c5c1008b5d0a6e30a41a681871dd9129e3c18a251532129a50fc9ab052d1f2654c87c90d3e299c51247c98bf6279c14e8567126e102449187c880c301840b649e78fe22f9a4ebca8515a126d6329814110fd011e29f80470535019e0338b6e8ca3195c5ff8650935b1fc455a49a996a229320f8c1f103da01fc4594977825a12120c0c181053525ce36e8c5692d3281c53182da862b2b34538422384460c5228dc12d0a361e72498c82707ce0f5a493c6151211244609784fe92131c84405879c91c7102460745e182621782462c6990cd9230e3f288a7930e31b244acf990b51210e3f88af50d46104c2e183028fbb15b415e811f0d4916563ee852b0b7e29d227dc4fb0aa101a60d5859480cf12bc03387d900d210741a8877a8fb313a420e85fb0fe2190e5bb84d516d2202c2e745af95ea210a033c34900cd0b8e34f8a6714450a3e2ee8415109e2c2c4ae406780ce0a3c2fd87f1057212bc302889513fe281c2768aed15e212345b4880b17321f6462a82e313b229fc096812f0c7e2c9c4ad82bd0ace16bc14b42e3851e019c3138605057212bc44a89ff140e13b42468b6917321f6462a843500d61ebc2fd87f117ee163434f829d05c62e6440585fb0fe206943a58311134e268436686d711850b8e17189990c850b8e25785fb0fe22fdc20087af0c0a0ae450384ed09ae144c2c6869f053a12345b488e3118a0b8c23e812d114d23161eb88031189238e30282b9140e13b42468b690bf6202c32788c717ad190e36b87cb052e159c2a0864305791f664db82c3125a1f62462c5fb0fe22e6440588c518aa1dc4470cb510f960a5c2b38c14918b268447c88fd0f9618fa461cc55052d22562fd87f105721ccc5b4880b0b9e075450389fb10ba11e409786450c7e29cc4d385890a81189e2148bb2851f019c2fd87f117ee0ae431389ff051e2da4200850907aa1fd41fb8a070f661e0a3ecc56708c50a3e3ec8627085210d403589ff00ce17ec3f88bf7057212bc405840112160f5440183f70f661e0c50384ed15da2bc426b8b0f112a276453f812f0c8a18fc47088c3051e256c462865891872ae44ad828d177522564ff82b9085217ec3f88bf707ee1ecc3c1806b086a200c4058a230d3e0a74453889511862eea470c7730a1d229e40585fb0fe20b8c4268a5d14ae1dcc322812f0ffd225632788c7177521f63c1816b17391f6631384af03561524098847d08020b8c1ea4627895e189c20083d48c4f0b8c24145cf862204bc23c4311833e0694322406780ce316a023c077008d019e033843500d6209c1f385cf06aa10041eb42db8fb22a0c3ec8af1143d019e4f2834908020f9c1eb80a119061ccc5b48b99101618542578895134e11e4241877b025e0b6c0008067062221f42eb8627052d225630a82b9095e1d2c0ea880b0c2a1fcc39b8b990ee229ec53987cb043a162431f8c150906050437b878314e1220e2808b7887131a645cc8389091a2da243fca6114c63192203c501080d21f62c5864e90eb046458c48738a121fd207ecb690a0e03f240cc7e916561a2a3a5c19f033a1d2c3f947f799262da23f7c97318510b9e24b82e684eb124c13a47e58bca243c5c347c98d32287a172c80b05c91ed654484828d271a9c3494785825e11e23bdc4af138e178423c46058c121fc43d78bf70f05178609482948b9f01343bb459b88020f5a22dc45b1eed15a657a869b1526170c3f580ff081e084a2b0c68b17fe192a296c6090d15131e74d86ff0de23abc7588ae11d4e23944ea8a3107d737cc58043d387d6185c1e9446b8f1e166a224ca5d180e29621f5c931124e0f7c64042f19f8e153a135c0dd0d420c0a11fc56f0cbe18c2101c6050ad105d633280c0817b1e145b4406596ca125c032409b90162f12032c0bd1e2e01947438d7105b20b5c0058b6516ce23fc5b189810bca31b46e686cf16d2374c6f088eb0dba1ed454884a9095e1cec4ff830b16de10d42198f99093a14e47b2800706b23a6c7bb84ad09462ed43bd85fb1a0a2a1c40586bb1b920c045808ddd1dda27547e3809b034a) (ReplayFast.packedGroup 6 0x256c55c45798f0621fc2c3865289170464251848b08f9158e251847c810b2da42aa853f010915764f485d312b914b64e484ce8a3f1e5c0684417882e12a424044ff893e1b0c08044bf90a61e8225dcb890e12306225cc00d068611be03a867a8303365c6cc8b671232060211dc23b16c906b65b58803035a2be2208c85713d223221d7c8790c350e2e4c083771b1a31b41e0851f18de36fc25d82d316c21ae218cc19f034a1fca022c04516dd01764388caa808b017427f812902620fe402e804509d2067c20e84d485c306745b4404580ba011448889ad10161e7c5b4406180c20b7a162c7f10a59082e08884a6829720f45a2406789ea052a02ecb6f08de10a429c8f77086a10cc4ff8045058a0ebc208820d0fe22fdc776834d13020ddc16b800b1eca019c257840106920e2c3c1805d058a0ebc23784291eee10d421989ff0fe210445fb89b91dda33cc0228b99108612e425f86cd058631544d4405d96d2375428e850910e61b4c2538a0709322a1453f89d91d0e3e6443a8131025a04bc2f08d6f166237fc170863f01121f9442c8c2908ce0a0c403880f00ba37340d3820b0b6a0c642bc818f01fe0bdc1fb89d514b215d445e862f189224a42118f168a83137c38344bf808a0b14208820d06922ccc3f88bf708de27fc2198435101610041c584af0c7e04b440189d907ae129c1ed84ed09ae140423e855104fa096c12c44b993020ddc16b800b1b7e372c367880b0692100429c8f65008a12bc78b890b147a0f544018ed71a0a37fc31f81251f8e04bc46189d908fa3e646c28dc703160bbc5ad8de30bc614dc7438c6f12e511be0228411095e1e143f883490e66217c5358b688823185c304890a87a72da40ce8210875f011416287f1069a12bc2fd8bf7041a10041a4838b07a627fc21484330f0611bc53f89d9180604b409787810bc218fc1418c11101e2da42088509011203fc3fa82110816088414e867d10ae1bd452b83af057911be0c584a709da135c289887c87a70d2462c80450bf612bc3c287f11016217431f43af95f6256a1c5c5fb0fe21ebc29083d4869b2a0c537431b8a921cca162c2c5086610d418d42c580ce10041a483e707ae0b14050877a863710041a489308577004c00b82ba85ff317456242e19baa2da43f28b4305c21a8c57a89030e3a102c14e42e19baa1aec487851e8403202c10042db960e199a15dc4350ef509ee40187ce84f303d414d4085810a0842106c1a50e95080639b87f283e3209c1e641d78f9623120c5c69f14ce16320c3c2db15da25a2031c5c10ec1017e13e889a808b01145b7404f9206313a022c34900be107421989ff008a26844ca89a718022c9c5908067095e013c02f843508661004498404f8fe2165443a80630932300c4ec8a8514fe04bc2f082a10fe230043ee89a7132a2c9c5908937009e2e640c58771052d013e5b48509011206d455784d70422102c14e82ab009e24dc3f887dd0b2a061c1e281d70cf5013e02783ef05f60bdc1e2857503e219ea031c41d13fe018a0f8c07f08c5062e2c48540830f1fc454b82fb09721a9418d866112b62e741c58aed15f6083415d40638b1a1a6434f87f117ee24dc253829d09da1b5c2468b6918aa1f2c14b85890a81017e0228995134e3004257878500c6271c23c8b13030e1fc459e805f03161dec150874916d212bc3c287f1126e202c2e78147094e1e8c2c48540831712bc23c8b1300ce0b120c3c4af08f22c4c094806708020b1449840638932120a02fc4af0fba046423c40459e2e019c2578fc7040227fc214841d086610d47bb8f650a7210041a4891f12160f544c08cf30c2e200c68283f706ee1fc44dc8bf71bfe049449b82d711861e0c0058dcd0d9e017c24c8a85150629fc4ec8e871f3221d409885e1147a119c6b780451dae0c5c6e48de30bc6063c4ea80630402017c5428a3d1dae10cc21a890b100637fc1a4898106ee0b5c005891f19e626e46828125118637343678e8708ce17ac25788751ade0c5c6e48de30bc6063c4ea86f909be27642f0803b008a3e6430b84291e2e179c0c5842913fe202c18088c7030d062e5b48dd50a121aec26b821118523a3c28e85a117121c2464c8ee118ce16b45a486b303b236fa031ceed00c63a1c3f88bf7083a10a429c8f651eee27fc033884318de30a41a68563178214dc18c86a905ee143c2ba828b17dd018e5b48c170a122cc47818aaf05fe281c17b89350aea112a02fc3d3069226041bb82d70016247c67989b9040210d42198d05024a230c6e686cf08521fc4485861717ee107420083d507ee24dc3c188031bfe14e47b28f7713fe3f1c78b84af094e16342768af501e21a7c6df8537053a12346e3800516d2378c2f1818f0776017c14e89e9051d017e7768a3d07ca3b5c7cc88751ade0c5c6378c29152a0d34743857311660b84177807f08fa04c40978c5d0aba2abc59981f100c607ac2808b8304f2062c13d84bf075e017c23743d3869226041bb82d70016247c67989b9040210d42198d05024a230c6e686cf08521fc4485861717ee107420083d507ee24dc3c188031bfe14e47b28f7713fe3f1c78b8067095e189c24c8a8513b20f4c7438f9910ea04bc2f08ed708ce35bc02283171b92378c2f1818f13aa1f643f8895912ae190c52b8b9901fe072c37d84108fb33bb43e48f03069a)) (q (ReplayFast.packedGroup 6 0x32e45b740b981722dba102c48716dd07ee65a8b6e83f32c8c5b641ed96de132c26941db84762daa0e6ca6d16d5072e400834c838715845b5418391ee176a0b0c8f70efd01ee03d8058803b007400c818082ab008c00f8180826b2db415983a7117d02c62268535086102be0128b650e762d9a04cc02516ca1cec5b3409788f22ec4241403b8e862d92013c19f09da1352012c027015202ac5b785490076264c01283c9133e025c1e480b1004e02a40558b6f013200ec00b80a7004a18642a480af09da1352057c0af132629d432f865d133e0fcc2ab87e510b21e0c2a48b6710be2a44408851314aa1aa44f18b688163009c0d28b6e815f15245624099804e02a40558b6f0a9200ec00b8993004a0f244cf82c9012f0ae41568543034a0752033c26300cd01be20f8788807700ec276802710060a8c05481350c160ddc16b800b014e26e44c980250c3229d432e865f1a0a33cc0558f990792267c2c1806f1eca2dbc7e38549036e11e423d88111522116c05780990a261414058809708f22a444c98a7502aa13b44c9899f10d60fcc2ab86a916d21cca0aaca5316de0a8c4cf81db13c62da45a888b512f21d1430e8b58812f19fc07f8a5313c62da46e9886b16da3b5c36c83f31d0e155c518815512061b4c6b78b671b0a186c18b86b7057605846e68dc90d761ae474d8de10bc637745808a951d1e2d4445086dd098e168475189790e4a1d1475887051b7e380412b8c6706ba096c77083b1097501be22285f28077009c05480ab07922dbc2a481b709a900ae31d8b6c80533d9415f402796de00ac5b48b6b004a0f244c983c50c3200ec0978c0916ce060c21f8a750052043c31785750dda1bac59e81c313fe01bc40d878309da288c2c682b916da189c1b4837105f211cc01c80970a92009c21b884902fa13ec25041c380562da41e48732830700ac5b483c9014a02842a4873280772dac01289930c3200ec09e80a5014215245b589a7058a2dac3f8803b16d60f245b3876f0e76126408886990e8a2d4209ec7f1021d00ee30c8993004a00ec037802b16d20f2428482d080df10cc21a88270cba29d201dc02b16d22dac01283c91326267c1e2803b13fe10cc20e8435104e118c2468aa709da2db42a184a705722a2454b403b80562da41e4873280572dac4d386190056269c43c8b6b0c3208043e5402b8fe229b2014c6e50dce18ba012cb67004a08145b589a70c321d2c5b74025804a07345b6886a804b00a43ac8024805308145b580250fd218644d3868b0d9616dc5a84025804a18644d3820516d608345b7402590f621e411b802901e227fc1028b6b134e186401584ed087a074c1828b6f0a5213ac260843314e62db41088827007615243028871004a281c2c682b90932306a015c02b134e08145b587cb0c320f241008b69091900ae30c89a7040a00ac5b483c90919014e4b3829c80572dac3f88a6c805308dc4ff820516d6269c1e48993078e0f1430c887910e221ec01584ed060a2d443e5852914f6070c0e58b6f17c610cc27584c10852209c5b687f10c0a18fc1a68a0715ca143c141880f100e0ae460d8a97005218c42c680250cc629fc2a48b7b00762bec03787f6805708dc102807f134e07ac0f68273030609cc4388879040a2dac4d383c9078e0f1430c8a9108ee12a423983990b7204f415089ff16d601fc5b6887f06da0da4029806b052a009401385b10402064c5b4821b0a7e00ac00189f30f0603fc0fd81f905a90e663e5855316de135c2848b6883070e645b78619027a1a2c0978b6b03060a841e48549004e0b7c2dc820116da2da40fd84a0873321e41028b6b134e0f2430c87cb0aa62dbc26b850916d10c163bc85b916d90b5652d8398857f3bb4396890d060908de00780130a922dba102c0ab015208142a48b6e840b2d9c1e481cd16da21b20e6c73b16ca08140e685b91179073639d876f093221ec43c89a713320f2430c8b6f0b7216fc5a881cd0a5206940ea89fd0296129c0c585570b0e1ccc15f4205891e1dba0f2cb6b0f9620620e6c5bf0932067c0f281cd03aa2b9411b82d5040a19bc14e82730fe218840858bc9057f277c5b442a7854e0afa45ecb510e762aa20f2c1e51799172605485c891232dbc62e886a90d31074434475384e62f223a7c7530e9e08f2446c0e7113507260e48c9082bb2244217888d02b922ce15c83689137155c14e85d30cad21fe5b682b313b6020c45f463b855a0da20c4c29b0e82062416a432d892e064a13ccb69033a0cb2025c43702de012c13c423b8c7e303431d414596ca09bc077823b175e05122b7c7eb0c6218cc2b785bd0f0521f603d887387560db2424c05500560dc227dc50309f504a6094843508f1210e247841d0edd1f96552829486eb202c54783748fbb3e447c08a17153e13cc78747d9893211ea3d7c2bd0c6e18c403f83f706d1081610b820505a91e864b6897516f51e5e41a8a008ef7216442b839c8e9327040c0474780fe01f421f46fb9e1a29da37aca510539199e03d8053174d19861378ab08c871d1c424462786d20bcc03f8c7e824f049c54e405996da28541b5405396da016450a80528c370ddc5b38d851b1a230a2e7cdc7034e378c47545b58b8626dc319405380b2014c1b540618b1601821dcc98106ee36346368dc907722b7c1c545a99f2213fe2d484fe8b2b) (ReplayFast.packedGroup 6 0x1c523bcc9e510a62d44464452593de27941a485c6878326041e042938fd6170c57a826a81a3236c46c82930a4a03423acc9d50dfe3a9c26f8c308ea72db416188668adf20ec53287388a5714ac2b7474b91e2292a3a2cd8d18d911963068465052d1d0e1f381f08e6b063c0d28dfe8e2b06940ce8dff18551bce5b7833d09ad025e5488096873b01cc33d421787460e744f787da83ef07dc10b850e8d7727fc4f143bf93f60efa353cb6f0366103234ec84710621a72352c66315e61e2a31fcde11bed18e6426809a8bb71c742ed43a5857213b41d245c996da0cd427580588a5b152442e44cf9b7e14742cf430581b6133a0bec8070ca902665b780990496185c29680ab0152029c2e485490a2614245b48b67109a214c0be809b10da1aa45b682cd060a0a5a2fac5c30c7114b61a48b6e813302645b784350866200a267c0dd178512e647e8c54871736145b38b651ae20e2a255c6a916d111662ab842688a72a344ad441f895e21d21ffc9ff1522114c52e42d393fe03fc22c8a5685470124126c7830891026604c8b66838b07145b7409990ba0262124c14b0316279a0fdc80b16b10266053809882fb0a8c0be83ff14ca299c04d8b6882fb2dbc15189fd07f212ec269417194ca17d204cc6a519e626041bb89b91a0a186c16b8dcd03da092c5b7840d1ba63784475834909a6140427c8513083e07ec29c84d909da3ddc7e386171016012400586cf1f323a6c7768f65049a092423c873b1522128c5b28d6f0fb211ec5eb84b90fe20c5c2498c2d01fe1aa45ae809b0c7e31dc6c28b0107761bfc4358b6d1dae14dc41e84df143a1a8c6df86b301321a8c6df898106ee0b5c00589b90c3637343678de111d60eec4fd87f10a72202c74d85730ace1b9c3798e8714e61e8c3f08d9913aa12ac16989a11e2e2afa04cc0990e6e202c74d852d0bae12ac2678e870c9e26444ea858b1e2e2e0c753817102fa313a04cced713f62e6429c880b0c2e1e8c3e5853b0b123054743864f013227543b48f171bd6314a352c24b16d21a0e2068b6e809f055402745f594ce2f122bac5870ae907b60f68b6916de17d4125840c8c7f161c28c88cb0f8a1ec408e862d82761a9228cc0e10b0e189c46544278fd61aea0f6c6831616202c0f6862d0bea092c30b85190c7e27f435584268d0717d444b8b668cdb19b45b241ed849617d40f68b6f17ba21b2029c5dd1016014a086c10d11a518fe3168b0c80a7178c4f0816500a514662ee8b6d0c0a14642c4883d12c210240a3870e8c5b18b45b482490c2e18142c585890d061cd45398001100603e4354863e8d072da42ee880b1616237a31fcb6914ce18fc58587a30d060a5a316c5f5049610345b7437986f22dba089c0f70225025635380948beb2dbc2198435100514be0bd871516c9086e14b852f043516fe2df85f48513327c25e87b3051229ba305c503096618b2189c3130c1500ae5b6807d09d600aa39cca27180a288a372c4af13b11b562098b6c8d731adc28e86b88da3162c329438b91fe0e2a33fcb6d0872016220fc67f083e1084401416982fe05a2363c07f08fd1aee2de823c89032a4424046ad96ca1f2c34cca850d46253a345c903185e0602341c85514ad126e1fa803f0935012e0bf804a8c63123c257848485ef0bec1fb82f68857116c5b942f785ee010c2158630832b10040ca467f849a2a822a6c5b70a9919b62b9866c8beb19744b285f48cdf10041ea42e796ce12bc173878516c9190e42b8b07151e297231fc5d916d2202c585873711bd07d60fa8a5a8c772d444ee88c8812f025c473847880f32db403c88728c4f05043298139053918863218678890f1a8c2434619845a2d222eacea30aa7319c2a98eb0845b08b42ea417396ca125c0b981488b533e0438f85a88c170acc17c42679192099c468460593d20b922f9cc5d08660b42091c1231281155630a89e50281149e0528b69104e155407b8526862b2a2418a45d58bd228a45b4800304520a6a093c5d512ca2572051c0a30066049a0b7cb6702de2e4c0b845e38bba278440586150ca9176e4818ba5030116e60d2898a8b670a5c428869c8b6310d43b745a196ca04642d9421b948a086a212c4970849160e25184ad16f115d646e84308ad301141738b64860b034c39d876f16ca12643e58567060915867708efb0e1a16ac38d87dd0d8d0d66141828106b2193a2aecb6d06620afa2a9cc6719662394757453581fe284a234c5d508d2257228fc4f31e150b7e5b380ff0d522fc416f44fb866225ba265c55d0ba6061432b44c7875a1ce225fcb6f083a1b5225dc5130a0a2b9c28744b98a261414529448796ca1f2c336448384be1f5223bc4a908521202170c2e10fed11ce43a804516c9118e5b784291765116e0218636888b100c316443d89f2220a212c11912890fee6528b6e834306840a786ac879314743418b68878b15cc3f88638877310bc218435b86b6365c16b82d91ae235bc5db8d9887332db41d6898882372d9c5b2811b0da10ce65b6833912250d060218340871f1ca42b4420b84162d921a6c3fb16dd012e0258b66810b0054042430594862d92169c2d305ab0e3c1dc41278022049a164c42516dd09ae075826a858b1fc43a942bf90fa2db2149c2930a3d08ee0d584b8846f27ec25f421b93f61e5a100c20116d50176478805c841b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3e2812d013206c41a4825103c2135a082c4c310162da43248197020a2d94304828308721f0c4ce888916a22dbc5b485090f460dac5538b6c887321e430485290c062a9c5b6436b8fbe2da201bcb6d1db21582016c0370059065e5b7880b16d2065c5b683350ff105563368b64803b2db419a8c4d1b3200740aa84eb0dbe10e41b582b300f50ea621483a8832f26dc2618b650c12190432485890c56180c5b78a5710162da41418509032e1f0c168819d13fe0e3c3b88296832f26dc304842311f2065c294466d8d4619b2535c7d90ff5248620e892094af0d245b747df833a0e3a261c4c3136e18242c58641101618ac5b48b6f092e045c3ef834b0a91292e08481070be91e5e01f80430f2d130e5b683310985290e4ff873a89b72dbc282842909b528c635086469453041c31b44c389861fe45b644c390162da21ecc4c31f320f62513c9fd152528765ec84ee87a727f4285415f81d603742dd84050606103c04583d280c72db40af80629433125c5b1842a82cf03340698166942b33cc4dc812492bf10a461b477b909a1dec3dc894681073c0478188fb010626144bf895e845b08b45a54a1396d2375428e894c940317ac65d44ff943213fa4fccddd13e7147458145a99df21c2478785ab153e16a24edcdbf125d147e605898515a50f0e362851f1e220f0c1d085a893af179c7768ef4916f01f445b436b86e2283c1b5807f07ee1fac31749d58f1e36fc2e745f58fd617d24d6c6170799037e00781b301bd26a674885ac93330a0c405824e932304b45b541f187ce07c243fc7d9159d147e43f851e931710bc307498993c218544c0c80b158d25e6413897a826704cc5b3417796ca046424b8176890b125c242446f8e0611bc38249758bf61e045b349738bb63112488ccbb122211be5ab8ea28147028c14a41218242097c12c433781120cdc237496d8bf624da4b4c4af12ed259e3518af315062b3a336cb65150a19b24b0cb6f033a21ba2f2c5e5170e36141e0495f845a310a4acc0c10bf619945be495789da135a3d3c84d0f4e2f7a283c5130a0e29724a7ca670f0610542e086868097012c5b3494596920604622492f99162c0c475892d8a3a1e52494cd0513721712492cc6d130e03ca025c3ab074e012a491cc45130e1aca343cb6d15ea1a1a48fc4a90251121e5b28a85090d059e09587f102cd2476405868c8ad71ae40d344878ad6121a2bfc57f11451e566e98c448e23299c388879492372da46ea851d1bba0faa3f7ce87197624444e58ea302aa08a47478c4d0fdd03ce0798b871b0a32f248cc8ff197a3132489c73f16d9216e34e8c4d10b635ba39fc83f15ea1cfc43347b18d921ec2450c6250d721b3c0d388a08977035425d412591ca0492488cebf1711243e75f8c248e0b3afc38246e1952a1b82486ca951d5124264ea86e091ef37d458048eb9bea30a21adc35b1b951de61ad8dcc80170d6c00542d785ae372a35cc2d71b99189616b800a862f0c5c31246b3862e1aca34ec3171b9117964c085e486ef26041bb40f381e6179228dc69d052d01ee03d8b6c85ab0b5435c45198266146a06cc0d90ef10ebe06e851883f70ebc0fd45b396a216ca2f9c5f316dd021600c80848b0b16145b6440d881a2dba3f6caf30fd921be5948b6e8e7b2dbc28481b506a2135a187ca91061d1cde141808b0cb106662eb87370e7902564fe809482270664089423790de08da473c87113660b0c21142c1858228422b2c8710ac9231639d8b64890f2d943f48486916b279404c48ab93fe1dba3d8c6cf0f6122860c78afe8f631ec457f461b8c360b5c4c083768c3722d446288a10dba186c45a819716cd186e6e9861b115523960798376918b23145b4461b9a0a03cc30d48a1916a2284462c19716cd22d66ff8467116a260430d48c396d2375428e863e8f1f2da46e985e90c7d16fe3c785be917b0b5c45ac00b1b9a1b3a455cdcd1bc223aa450cdd316d2002c36986cf0bd236fc6e545038a062b6233cc1790cf1113e5b5825f089d225e27c8c6a910f3a6c75188548477004c11d488380fa13ac0d489f890ff1b14559487d85060a043f9460d8c1a32822c2caf50b0921de15c883f16c521ce254887490cb2bd41df464b8c963004322451f9db22db4362851e821b0434464485f93fe11e2415cb690e42202c415412f825e11f242dc8ff16cd21564328c6690a32dbc1a484d69093004c006833f065d1a9e00b800f00262dbc2a486a68d7b319c5c58b570d7900ae0158b6c908f2d2441cc01d0e3a30d2348cb6d00563172347c09f10b513d65858b1e87c320ec348897f075a2db2138c4f504e20f84347481993de27941ea4811907211340c94631825a18c2400c609141118d64af86348f6f1a6c3db47f7950a062a3cdc499092e2d943fe88aa84431e6c1108b68869b3e645b7819d1f8e10b4458841d06990b6e547880f164e0b6a2d4ca170b511f765b687dd000d00ae1fa802a89771e0c3d184ba8b7316e45b547dd8572150a3eac03f092e0f9c04047b18b9e063a3cbc60917a51e2e15c8bfa861f162c18784428eff1dfc42e8b6680f710e403d829a8f0b13b426c477f96de10cc21a88028d6f2dbc19a86b70ff2374a259c4b3080d1d464e4883f0f6608fc443829c868b2db41a287508df30f8c0f846e18dc21be45ab8ea68e2b34140798abd10ee) (q (ReplayFast.packedGroup 6 0x3e640d787210bd20f7c02a8f171d0e3ddc01b87eb067a2cf41978f651a0a0f5430b853911ca27bc3ce8625013201246ff864502061e8c6c28d8d124a1ae451e8e9b0b0e05c47e382451dda13cc15b830b049a2f44454885305263ac43e58ed916ca35c448c82fc856f23946c28d8d124a1ae43128b3d0a723d947cc8f77152222bc41188751d6220a45b28d6f15ea32f476c801d05f909160b881030f4601245858c950a1e2a4435481c9167e0adc4a341c787fe11f20d7cb69154d057e57a8837140d018e4ad8b7c80ab182402a806316da170c4db8a4b02be0c2447e85cd05262bd45fa415f8c12018c5b689b71496170c02a872116de00dc3f5851905261dc457a834902be2db457a87210d46209418189a107e5057e5b2849710ea290c41187dd061626844cb8bd1053a1a3404c852107ad018e02a872116de00dc19e80630e76046424b89ff1046057c2c3810482bf01545b780630e7627fc08c849710460c2c19e87210c1200dc2f78bf30b0e16245e28bd70546144c42982971732057c5b7833d0ff1057e25b808b02ee1dea082c7f90209018e2c380370c122dbc02a872116ca1fac28c86a3154e018c0af8b3d15222a3c54688c1167e217c0b885d7144a02f43528b7c82bf13ac08289ff09b22e544d08318820b0c2c45185d70179018e2c38b6f16ca00dc02a87210d462a9c3f585190c12018c08187cb0f46214c0828b3d07be0cf454888c1167e05c45128a2309da20c44fa8c890a26071c4ab41058bde0932031cb6f16ca00dc02a8721154e2cf43f585190c121f8432583ed1336273c41183cf020901565b78609006e1fac5b48421020601545b685c3136e292c3b88af51656109c5b6877116562bd44db85c302662da43f586cb0d461f2c16180630ec2180c0ce8783035e022c0ff815f0f4e144c529850f13fe025a0d7cb6d15ea0a74209883d08f606bc28b824514e1109e5b2873b10ea10d421987dd13420edc3464055954e2da2021c7831052288c27682b91062015414e82ab0a5e0fbc3cd804305f110862c48b6916de00dc3f5842113360d24284842716d22dbc1a487f8884f2db43b88b2b0c96146414081b10132135c0f0825888432da45b78609006e1fac0ed8bd90502142442888b503c22b0a1dac5d7017908ee00e83b480eb2db414a8983047601d41c285c887db279401b8b690e421fac325860907da07145b489ff06162f121f6cb690e42205c28980b8820b1a8c4ff8a491512125c0828bc5169e0ada1e7cb690e42205c28980b886f30a040f6825886d71e0c41442b790621ce207ccc4d123500de2c58283006e067c3908b69056e03e421d813116de10a41bc42b7806e2dbc3de87bb0f7e1ca43f582b706d627240aa86410b1218ac47387ac86d70adc01b8b6f0e422da43de87bb033e1fac2c58b6d066a2f6c0aa8509081a1a9c4ab89ff086619042c38589165620d41b58117104e148c2a4436b884e1d3c3f342b7806e2dbc3908b690f7a1ca40cf87eb056e170c284834909ae13b42068b2d0d4e27fc219880f100e19042c385891656214c41b877114a207c431982bd1386273425e8a0710522d941a081190afa208c1f6868514b10d1e5218af511e620dc3878a510b0e1052085c72902150ade01b872116d22a9c5b6429185222f82128cddd13e5070e633890e83471ce427688b2830f0fc45004169989a1a2c34e41459d1e0ada085c58911c5042662689f8820f3134645410596ca1f2c50f40ed821228a2040c10b020e19c2037c4af08e500de4058b69006e2db419887f8806f01bc4058b690c822ffc403880f05061fac2c585c315ea00dc08c861f0876020401b81050f5a2dba040c62b057a08f422d83f7138627340768107143212f424b8a430572288450389f1068217b42be82a907da068a01bc06f15ea170c01b87c310162da43208bff100e203c08282830fd6162c5b281550d46103c12880810c56270c4e684bd16de0d2439989ff030e2b9415c8b7481032da41a587770a4e0d1c18d8b6e806f070c4058b690c9a00dc04c8aea806f36140e188ff10162da44dc8d05020a203c4038bff0c82193403782830b1625d421d81451ae237540b48cf305aa23946c689250ad632f46268ddd184e23dc00587790d9e0eec37080811db2137c5b685391eee3d947cc8f171bfe160474882b71f8e00dc51e8886810325d43f585c315ea18ac15e823d08b60fdc4e189cd01da041c1a08a19097a15f424b82b907da052404087410552068e24b8a431046288452881a313a105a60e1810502d10ade486891082d31eb45b74145828a05a45b741c3820a203c4038bff0c8219344058b6900de2d940a28b6f02d32db41988509094105163f5858b039605141a5877716de0d242a48732828b18ac15e89c3097a1fac35182510132070c3758b6f0b1a0d244ff873280df2ffc320880b16d201bc0a28b6d0662139a0a2c7eb0b8627241e2823d0bea2d940218491028901be4058b690c822ffc08282830fd6162c247878900de10844bc81690232187c1b5844116e905a624787eb16ca05a4247844116e905a65b6833107be0adc56083d5152e10ac20187af00fe2524278816908fd09461288ba316d90dae2478b6d07be126c15b8ac10d8e10aa128c97b079e18aa0b4c0f502d1065e38d84fe820b2dbc4058b690a12193430487eb020a) (ReplayFast.packedGroup 6 0x65c2ef422d86be2db2041ce871d363c0478183b3010625fc757822c832f3d9400d835314d2065a1afc4eb06bd02367768ee10e5a02321afcb6504de0d7a0cbcbc1032d0ed674d83f1068d0e964058464873f3a447518854873319cc5cf43799d0e302a1afcb6d16ca00fc31042219bd608846f44023804600842bd435381b6037463b424981ce03ac63b401b8032006c2bd404f966e3d947bb8eed09be0924027810884932cdc0a28e8f1df23a8c386824880d72d8c39d806b12f10d1e65d867302890ade3d682b68673229c2f2418195b60602195c7250ee20a5a184cb6d03520d0c34842fd93761fb2178c42908490ade5b286a30fd2162c3bb8b3d07ce2bd43908b990b0e162440584610c2e02843ce85490fb221943fd82970b761d82126c30b1146202c390882b017a09342eb892a84933d947bb85df0b563abc75888b106560d7a123c5bb080a103c625417b96ca2bd418181490b8205ec3c6829c848b1c843f486a30c961d943b041c7838e1dba11dc4a90852057608c848482ab17ec043c02d006e01241d4819f0e422c4c2168b6880931e741d4402d8bf62dbc024802d010e2da459e89c9149620ac149829d04562d9401b87210f3a290c124408796de0124016879f04562d942c5808702aa0d2c123415586921cca043c049005a2724525879f047608ac5b287eb02aa2bd441f83490a12170c2bb862b14121ecc3c1824513fe294410787a9105205742ab8a81110a0524002884d061a25f41f0895b0e822a3c043839e848f045c2a4424586921cca11dc73f154d05b64fe87b6805b2dbc2fd802c8217162c07f816c805b09144158587005a0a744268049085e0c3401b8b6d0b121fac0aa8b690e420cd459e810b04921a3432289fd047620ac5b4872113f61e8c2db8b950bae254419c80bd122a245c3c88471096a0e6408d89c5048e0f12124c30b0ade1264411423b93422e5418f410b97e62da43908049006e0264197887102162c6c11d402d80922db419a824516d21c8401b88170a261fac27b85870b1212dc2eb87a305a210d421986a110561e0c323863d056e1fac1228b690e4200dc2c5804902aa2fcc25b863d16da0cd440b85130d42161c415878309ee16242eb87a30c8e255c1688433005a1914346808b1342092411b84490f9605dc3bd42b783e21d7c11e427b87c6209c2cd402d813206dc223802c849301245b48721006e2a4443a823a848b2db45534155826604640aa423b90562da43f58b65150a1a8c040878310be288c2b7883511460ed435641c98d7a3b820b4cd8d1249057e073845882172a4425788d281af2c8459389bd0c1214aa02ac1b106f101265b7804916da00dc59e80550e420a4c08586010f3a035c149872115ea170c3f586a30ec217bc2c3829d0ff6104c3ec410b967a01245b68055052600dc2fd80d70bf60a4c57a858917e61e8c0a5809a81af2d9452188750b0e2a4418585ef053901560248b6d00de3a6c59e8af51f323b5c02a8f171d0e00dc3f5858b1baa17ec08582a10e561e7406b816116d9035e776815f11fe1cec52187ad0a9233cc091837713722fcc6828d85013228542e28dff0c8a249406b88a102122424747814509be08ec6b88c270baa153c7e3415f96d214241a48af50a723d942e18f171eee2d946b786a305b214740ce840f0ec218941088d050116021c5f9858701e622240a18d850f061ae41a98fc70d4e135c5698cbd13fe10cc3a181e10f9233cc781816905fa09ec6ff410b8bf60d246ea8b6900922db40378e9b167a2bd47b28f990b863b5c02a8f171d0e1fac0858eed02be1cbc7e386a713fe10cc4bc8d0519e603b44dc858911ca28545958d850c4a249441b85c50d7215ac52880d70d9e1b7429b8b371212137c38385ab11622a7c7878ef919761fbc63b8dff0a4207220afc0550092042c2fd8dd516d22db40378e9b167a3e6476b8f171d0e091457a85c3006e1fac35187610b122fcc2c387a30286052c3c1894702be07fc3e58a27052d09165b28d7111fe1cec3d682d9086610d467986251372179407c8d051b0a1ae42b58b37184e0b5436786dd0de23a3c0a284df048a0edc5b242459bfe1754178423b8dda1bbc12441c990061182085c5fb06922da45b68b3d15ea170c3f581c90e5e042c35389ff086620dc479897914a21a1c076841483932db442b85fb16d22cf401b87eb03922da42848b6d15ea170c01b87eb0d4606742078211072a16245f98587099a08ec04c864483932d9439d8a4310ea0d1c2c38a9117e6091444086450392257a122c1ed15d508ee3d18b6d0d961f2c0af8409106e253a084cdd502122da20d7c69d130e3132082c41d154103e668280f313722ce406bc8e50ad603e447f8d6f0d3a246a06ac56b1142063c3ac404996de00dc12281af0c021cac3ce8f990bd2035c06a83df00aa3c5c7438f770fd60cf459e832f07aa3d9468289ef0a72175c4728099009218343128dff0c8a3f1c6c28d8d124a1ae4367810500aa06bc3958601006e0cf41ef824507aa27bc59e80d50bae035c306879d03060dfc1c9823b13fe0b4211dc0490f0632545488823167e20a41d28738820b28f474d810513fe290c3ec8b651ade1a8c1688cbd0a2614246e98817017a31dc3fd823a820b13cc7768fc70f060cf4395879d0bd20adc082424586622da43fc41af96de))) (q (ReplayFast.packedGroup 6 0x11e40008b6f0a922dbc0508074829f1eac4bd8617014a02842e3879d0c8a15244f781550d9a273c23289fb10a60ebc126414186660be2084c04301f62e6440587210d461fa45b7801d15ea04244bd83490c2e029405085c70f3a19142a482b713de1f6436683bf08c904265cc880b0e421fa432586cd065503ee5b7841d0f1102c654286a316d21c84405882b13ca0dd4438808702aa10c438c88dd11b610bc417808d15de02c206bc7ab066a0aec4cd827b0002119206ac9731691010e5b7804316ca046424b8b6d066a08b400e408796420bf2041c32506520892021cb6f16ca00743d6808316ca007443b8af5148629440438119092e208c5b783e70692055401f89e50086279430a8af514a2083c43888cd0706211446c808505fa1c5a021c2f517d6010c4f2861516d2202c5e24087883e2d92042c5c116422c9c4d9861513422a8c2f88185029e05f2041cb6509222dbc20e876e809f2dbc19a84f6808732a4246402986ee363419c85c5035e094200ec463003a2dbc1a48dff00522da402180d71f3214e467983771a0a285419c856b031e2da435388a1005a3ddc2fd8b6f06923f1c78b87eb00de3a6c043886317ee3a1c484804f0bf6218c74386a300de3a6c57a8f990a723d945b485091a0a285419c83491e2e0ddc3f58eed092e1cec52184330826020c3808861057a279c1fb865d14a20ae4499893905e63c0c76b803501aa0a54011808515a5013e6b78b39009e1fe476b40878a7233cc1bb8d05142a0ce42b5818f11422da47bb8fc716ca35c447f8a43167204240438e87032e1fe476b40d78ff22db2043c5c30bf61fac0af89c9047e18bc44e804a81071a8c2fd87eb15ea2fdc2c684a712da020c4e1880f100e0a22041ca4d0281012e57a8a990f061e92021cb3d16dd00a67bb8cf306ee18946828a1506721ae436789b9003a2dbc78b8dff1dda3e6459e8f650a72012c6c285c5035e1e4c0c783bb00862db451e802880972dbc59e85391eca17ec016880b12aa1c843ce8f991eee33cc1bb86251a0a285419c86b90d9e26e41a48f170fd63bb45b28d71092e290c20f869d0ffe1e4c185818f077600a42e18293053a2f4459d810e80871a8c2fd87eb0b862fdc57a8303029620f418a879880533f1c5b68ed909e6081c1af401d96de18243f58043010e210c351816d02f637fc00e8d850086012c304808710861c847cc8b21164e0ddc6c683390fd6266c4d3899507be020c21888410afe00a42e185bd0f0601fc351875f12960ae407d402987be0cd43518fc706ee189435c86cf1d3618243f58eed087e13ac31987611d0e136c553825d15ea2bbc233878f0a623b642ae818f189a242459b820709be0d1c74783c51df23a8c01480d718cd05ee5538b6882db2db44db85c315ea1dc40b3816d16562da42078509033a0844123808b0f960a5c3d189e50c9e0a0c1c7416d97321c8435186090fd626dc4008af50ee204f40b38761052e1fec20286eb0489046e14b87cb146503ee50383151155035e5fc867515a5023635487108097010c30487eb00962db44db85c30ee2059c59581e50d1a23f42c9404b915a012a041ccf31251012e5538b688087035c5b689b70b86010c57a80fa8087010c06b8b6d167a012c6c28fc71dda00746ff83771b1a0ce435c8b6511fe35c41e08c4d0f26063c74d8e87166e3b5c08483471df2189436783bb1212137c1e28e8f1baa2db429c8f6504763ddc7cc8c270baa3b840468083078503ee5b289a10fba21d206bcd8516ca35c46ff80431d0e007407d8b3d0236035c5538b68823713cc7768cf306ee363419c86b911fe0f0462687930c4a1b3c0c783bb12123a6c59b82071d1e11bc3838ea30232125c23b8f991f8e3b641a38ef90052154c68289b90d6d03ee4568aa716d1035e5b28119092e182404382931336269c41186391191012e4db87eb0c12170c0878b650f2e2bd440084970232073407d834109fa1b6c08d81d1037a102c0bd40438c121fac4de816d003a2d9443886090086021c0258b6502322482025c0d71336012a0b6cb6d0b6a170c087816d16ca124420e81190902105c101896116d105b65b685c3137a05b42c281850f05080e5b284910c122db43f585c30aee26f4087820302322db43f587530d3627f4185817a840f2a9c523404b948610c4449888b0e71010e4568aa716d100765b782c1008a2db400e8b69154d00764938d8505820ac45cc860907c2021c20f8d6f078212bc7e387210d463e640228b6d066a0ddc6c683390fd637fc3728479075211f44ff84930912202c32586cd003a0d9c02580430a12081a025cd85092627fc304808716da0cd425784b3008614240258a11011208240268548808718244aa8b6d09e63bb476c83771b1a0ce435c87930c4a1b3c0c783bb1d0e242426f87071eee17ac29c8f651ba6291c74781451df20234633899b07be16b418284650d7e010c6cb436796da10fc17482ef00fe13ac1b343e18c121c843f5891c85630b040228b6d0562107419a84c5138e3172160c41f16c905b65b688670b8605b42d1427f95de2bcc5bd422384460fba0c0c9030e3a0602103c27f050e081c160415f8bf603940af43cf88022bda1e2ceed0e161c1c77c84f31dae05121afc6e1076a137c2d441979d363a3c7518eed12122cdc1da84df1df23d94776870b0b56) (q (ReplayFast.packedGroup 6 0x1d2028c05116dd021e5b78857150a1a8c5b683e313fe10cc21a833d03721be404385f701461d1c0b6405196ca1a8c3f4801d10ae2db41f181af13fe10cc21a8429067a07c441381b907ae0b6c04f81b310f601444cf899310f203640a780fb09da2bbc5798193151a27a451680df0d2e0c9c0d882968327288c15c837f141d03ee54689e916da01f45678a250cd20ae453189b5145a037c1b7880701f60c9c0c941b3813e00745b6833d035e0f8c0dc8b6513d227fc06c84308363176432b41938f421a0206fc85713d228ac265878281b32db406c8967057222da06cc6a316da028c03e816c814727a453380d90e2d027e5b683e3067a06e40d78433086a209c0f8842916ca007442b89e913fe068c24c8a7f1506074443d805110f22cac04f887d1046232c0d98033032623a405180df03621fca0d9c879085210cc4f489ff0a9206cc15080df16a21f2c04a80d883a3007442b89e916da207c59f81310bc206cc29141bd82aa2dba0dcc615135906de4f48442835f2dbc0d181ae82cb17042e9876102ca19420d7c19d0d05068e00e8b6916de27a40aa813d0c0a185c4bd419785060a040ed41858b1604f20bec61510161fca0bdc9dd10e20ee20b6c1a31449057e30a8497007e046400e885713ba21ec5a8815f13ee126c1968823148629142e585d915e60ae45f588cb0f0e1bd20afc615092e046442b89dd16a20cb44118a430bb2232c52788ed11d2028a0a0c9fd16ca125c01f811910ae0cb44118ca7119605cc190413d8c2a0b9209dc497007e0464016801d10ae27745b788431046290c0c989f7119623a45f588ed0572259c30a80a3149e189c2ec8ca716a103ee148898c81bf18543028b6910ae27745418a7f0e2e028c2c88a4e81b309742cb85d30ca1028e40387170522297204dc56d0c5901e609d8670803b037c00e842916dd01d62148b6e80db0504197401d96de01b45b48509003a06c4140812d01be10cc21a880310a2078412c407393ca0262036c01d01be2dbc21a843300da200c1a4809b0d46202c2fd832f0daa03ea036cb6f01be026c5cc841d003a0554219843513fe185440580d90a9601d400e80df086610d42a5841d0d461fa4096815513fe0114372841f01462db4036835103720e74039882b0116196440d84ed02fa255a03ac9e516b2293c2aa86530862022c3e9813900ea1a8c3f48af502960cac181829f034a01fc14a83f90cf501d65b68335027a13b40d2815f09de2dbc21984350a96202c20e86a30e4227fc19a83f500ea13b457a8079066606941ce84d70a92144c0198c8905ea08c40c2413d8d46191c03a40d9901618545b780df01362e6420e872102aa27fc09e8b6d02da27941ba8aa716b220b40b883050ca60364218866302f609320c2c499144501d635187e916de20a4503824105720c0c51c893d00e905f61c2805882f72a3413f86a3144a09045418c7d191105b604d80df16de007420e89ff027a1dfc1e78b6c827b182435187e915ea052c4db85c3027a0c0a04dc0df16de10cc21a89ff003a04b45b285fb02da0d244018497065e208c2588b6d06160a4c04d415f885e057c3c689570a2607da0b6c80b003a17ec06f8b6f02aa10cc4ff817b15ea2bbc5798b6d066a27941ba809902da255c289865308a62f5a0bdc80b003a17ec09680df16de055421989e50132293c045816d02f605f406f8b6f0fd627fc0aa8b650bf62794405865b00fe09ac4a3830b152221d20bec3510cf505ee5b284970a92048c01a847d02b605220b6cb65092e04b412181b7024600d423e815b0abd057e3c18a31085d053e4658c21119d04264f2846481bf0424351801d025a2dbc1a489e30e5e2da406f80a7190625ec60989ef0c2a202c1ba81551732273c0fd89df0c9e232446685d7109a214c12e81391912189c4128afd0f1a1c4c046855a81bf2dbc1a485fb003a278c5b4872f02121a8c3f480df025a053c12580990f0a20641ef8b6d0b862fdc5358760829f2dbc1a485fb003a278c5b4872f02121a8c3f480df025a1f640a7801d025a1f645b7834913c62da439781090d461fa406f815f038a00720afcb6d15ea26dc40085c30ec215b43fd414f97462db45fb8af50b861fec3b0414187be206404c4109803a2b8c5b240fb87962e8c5e8829316d9037e247876e81b31b3451940d7850e1112058c84d11ae0c32044c43501bd010e4f28574803b2dbc1a48b6f003a10a428282d0803b02c400e8aa716d900760588b6f003a03ec08480b116de1dc4021819f16560a7c044834f06a20fe42a480df03ce1362021cb6f06922dbc06b8155053e010c08489e50ee21854058873313fe2bd45b785090d461fa40ce848d03b2091c10882970fb6036428540fb92f60d2405280a10a921cca044c19f16de142439784d70a9202240ec821081b30a0c5aa40d781622dbc06b810916de02c428484330a9206cc39e808903b2084206bc733069e0fe40d980df03ce1362058c0430fd22dbc00e8b690e42202c5cc810916da0cd40a7801d16d204245b683f516de0cd402180fb1732202c390882b0d461fa430a89270c961fcc0aa86cd164e2c840588b6900861c8440586150fe61fa432586cd16de05540848b6d1732035c00e40b181622794527857916b211942eb843101b227ec548812902be00cc59f8a230b320ae403c814082bf) (ReplayFast.packedGroup 6 0x79a1dcc65f0c6d08e608389f30f2a23aa00dc023003608e2194c51304090c9677684f3042617ac1de42279dae089a170cb69064a0ca4011801b0eda0b821cfc0db1119064e6ea8b690a3a064a118cdd516d22d946b888ff0b0100a66ea802916d104761a4866e81db03b4465811d04610aae303836680f7008c00d8c77055601ea109ce9b07720ef4339890683873a6c61f81c284170ddc02886b9073e261c04240f596d20fbc07a820b04250ebe4d481c883470ebc57481a287d33a6c76b8b6d060e0fa478088fb0a3e1b021eec23d1de9089e1ee80e5044d08f674d823c87bb3b5c5b68a7907ba089e74d822687e7008c124861883b70f240b281da86831ff45fb41c3838619cc1a043ed89e60eba1e7ca9f07a21c6c0b683cf02010f861798550879f2d4c1e4816086472d9c6c288ff0645083e7438c7081d70cd426d40e181c203ac10741e586ee07945b3416996ce23940b441659f2205921e4cf9111290f16748890c82db3e640b643c39f32169a0d1c70503450efe26f81a2877b1c0c38343b98e0a1c1a1d7c7050e1102160428792873f31343c943418d7a243a116cb8d0459094632f825085130e7c1a0417d85122dba065c17d16d5022606980ca802f005c044439f80a2216a1cec3bb03710e6e0c787b103710e660378990871f2db44db88f10c12091e0878418845f091c5b6412b96da2bd447c822e813b1024095809c82cf2db42e1854302ce2eaa03acb5100e90e1638e890311350df6054884886df36fc5b38cf306ee36140f28dc71a0a09341a043678ace2182028c05116cd0d7e6b8834f16ce2d240bb8238842f15643dc8216865b1ff42b989bd06590d765858320845308a458143539dda13cc46a4351895e11f21a7ccf31a0a26e435942f99b0a2d9c4dc82f88683276c47f8286867f197c4ef433b810a377219cc5b70c6d08ae2de822a866f0a142034333815602a4296433181521522197ceed09e60baa196c5b708bd0c9e34c8b64822b13cc5c2405584be045402a432194ce2ea20c8cdbf16f208d40c8894c862f278444043158a260812186c9ff094d0c0e1d0834c85fb006417e42ff9b7e35bc6e986b316d22d94423832285fb2da401087c1175a15c217cccf31a0a093449140d7895a035a17ac5fb0fe22fda179cbe916d504de5b58281026d0b2e19f83df07ad0ade67982b68583017c54d8ac2856f26e414342b196d60454138844f05061ad2147c5fb051d0a4632f8c74851f202c2f74289883a2dda06cc3771b7e0b5c6b785e50b9e0fac4dc80d8850f36fc6b785e51b8e2d9406c837d160627046df892f16060f240c0427f9dea006c61c427199622daa135c41d0c61097616b818684a3083c2ab424d99e624a2012c025079d092e6df88fb0766251411089d31409091e5e7829c848b0b0c2ce42439d36063c59b834719762c0c11089ca84832dbc284819d09d20d2426b423f87d624b447b423d873e3b8209bcb6b026e02ac129406d866201b2118c1390c6d08b674d839906b908ae32e823c844f29e437d88fb18821b02093c8f1024d080e54f8a7916a6080a111c9e50bfa2f12019c03316d604b41118227086610d44b54227869200cc5b5812d044628dc142822504fa11ec24984d309f210f450d80a712e108962448562844700cc0d28b6a843b2784563420f93c223c414741279616049a0f2c1e50bc9082e1138222841320ec44f42079012204c5bd42039eda3e447be85a502ca076a0fdc9e90c2616241ac41f7825a0ea20f8cef518ee30e20f3c4a312ed049e42b89dd024d01e608e807883cb261c3a241db82c204020eccef506a630e2028c0f3130e01420e8c28301f506f6204884a83633db40d841b99d361bfc3398908836f3c2c1de41b589a21c7a0d9ca170e3d06c650b8f82835f3bec78841a39df21c2a0cdcef91e21064e31286d2830f1894367400b80161b3a0bdc6c90d9d05b67e3872682cb3f1c24f41619f8e1b0a0afca1d16dd05562c6816c819b033425d414f85fe2dba0a0c48f0629035e28680d682770a1c3054125916e2db2065c0cb090d046e19d876681f7192c5b5408d8d3e023206fc19b066d03660428316814704cc42f409f892a09c2043c187076902162f2869c80eb04ac08d4051824a31b2020c4df0e1100ce02881af008200cc022841f16c9010620e8b6e80672dbc0d78433086a01040d789ff0852014457a803310ee294400e802d13d2185403a820f02f6021402e407591e221dc08c885715ea0f9c01f849710ea0bd4411881f1196264c33b88ef07361f9a020c82712f500ce0d78433086a209c4bd8b650d461fa400e81af0852215c01689e900a2058457a89ff11e21dc430a87cb010e00740288161035e10a43b887cb11e208ac1f386a30fd200b42198435104e27a457a89ff0346126401987cb0c2a215c3948b2b0c762d4410e80df05960104503403382ca00cc1ab81b500e214f2019c857086627fc2a485e1053e00cc411829705ea232c3498074810f1634088820b01be0594394863a80eb23bc5c7404180821e2a028cb6f035e10cc21a8b6d067a09ec028815516dd0146028801d00ea215c0db8a9110e901d65b78051092e2db408c801d10ae21cc01689e9104623245b182ad035e10d419e81f1027605040af405196da068c5ed8b65035e007402881bd010d01460d78051005a)))) (q (q (ReplayFast.packedGroup 6 0x3c5c7768cf306ee00f45b38201003a1fc42fd84631b7e3ddc16b853900da27fc2198435083a3d9468289b900a2173c0d8828f101603646ff839b031e018c27983df07aa27bc182812103660c2c0a5828d151a24fc13b893b15da02fa0d9c29d0642062c289828b15fa2a0c53f820512b60c4437582bc82433b642a085ab0e3605b4080816107922d4c54f88d506de0ed2031cdff10160a3c00e87f11dda2db417a8121091a13b40a584a7053a2a0c53f83210efa0a2c57e806282430484190818b05162bf45418a7f12b60af45be86eb0eea19120d8ccf306ee2d9c100801d1b7e0b5c0368433086a34144dc80510b9e10747b289ff04ba0d2401e8e9b1e2e3bb45b48dd50ff214740ce848d11322db476b83eb1666139417a83bb03720b841108dff16060ed41df85ab041d048676b8b6d19e60ddc6df82d71a0a26e402885cf031e0e6c7b285391eee0a7429b830b0a822a442d588751b0a0dbc38d82ff076a048206cc349025a0694401822516660f3416e83ca819306c40ed406d96ce1e244dc806d1bfe2d9c100801d06921ccc29c8cf306ee36fc16b84631eee3a6c78b8f65019221ac68280510b9e1cd46c2836f0e760e6c17f83f103860c9406c40c99eca01b46ff8b67040200741a487331ba60b4428084f90a720ddc6df82d708c63ddc78b8eed16da3b5c3b7873b0912124c6b78b830bca03242e78899046a063c1cd8b03076a0efc2d5871b02da04040b083c916a62a7c46a819b1dea08f46c283c1049503661a985ab153e06ca036cb67040200741a487331ba62da4168850109f2144c29c8cf306ee36fc12e82d708c63ddc01e8e9b1e2e3bb4096806d097e06940f389cf1a0a0a3c5b68ed71eca13544dc805105ea13942e7889917762e0c521876f0192096c13e8d6f046a2b0c1a780d90132326c1dd81b9037d08065b3834916d604b40d28b33040210cc21a8803079a0f2c12a83db0806089454d420187ea2d9a0a6ca850ea1048676b8f65047a3bd40d78a9f16a60f241e1810107b23e3c47a8a79044e14dc3fb8e868017002c0f28778807b3a6c1a48f171dda33cc1bb8b651ae2125c2f286b916ce08ec08c8f77093a080400e8dbf0b9e14e40908dff0736063c59e822510ea3d942568d0513720e2c1f8803d042616ac38d816d020205841e48b53153e23541da81c31dae3b643fc8dd300ca0acc1af403d96ca00f41d880e9029904865b284970e7616c4219812084032d941b2873a83970f440d9cb530366076a030c3f716ce018451e806f16d901861fb8b67069217ec10187f108c609040e5806d07be07341ea81330d9a202c10089ef08060ff43f983190f961e8c0b88763166621ac4298513038e143c1ff82d30aa21dcc030864e839709041fb8b6708c6080c3f885fb16da072c17781cd02662cf419d89ff051e080417a87830f9620dc4298a0708922bb45478a8d1046256c57286e705790cee1778dff06ee0fdc5b3801d1b7e0b5c10187f104820d242fd81cd1b0a07942e7818f07362cf47b28133044a3b5c5b684631eee14e478b8eed0e7611ec23c873305a235bc24984ad1ba613e41e08b831132032411a8b0307b90bbe76b8b67069204b40d28b33044a0bbc21984351006133416e846085df2d9c096822519e60ddc1fb801d1b7e0b5c4dc8d0500a2173c25f8f650692069459984631eee3a6c29c825d1e2e3bb439d89e309a6135423d8d6f1ba61404272834f06762e0c47b80c904fa096c1ce82351586326c0df809885bb100c1fe83e5058106fe1da8819077e0bbc16e83cf1d0e3abc0df819a84830fdc1018e9b19e60ddc5b3801d1b7e0b5c12e83491e2e3bb45b48dd511861a9c399819d04822a9c28e848d13fe10cc5998f6516da3b5c27282e11a0a26e417a805111320fac1ce82211bfe2c0c1da83bf0b56083e1a68a9f11aa066c29b8ef50fee083a110c0d7025a200c26687cf07fa089454d42039d360fdc5b3801d0a7233cc1bb8dbf05ae09741a485fb1e2e2d946b8849711fe08ec08c8a430bca208c7bb85cf07f210747b28d05167226e4083823f073a080c185880b076e01b41ef87f91bfe0f546e9823917a21acc1f88221064a2d242d581c30e360d4c54f8406876f33cc1bb83f716ce00746df825d05ae35c42f285cf16ca23fc1fc8433086a2ce4083823f073a10747b2823b1eee14e478b8eed16da3b5c1db8dd3024237fc202440796a6076a202c23907bb0ed41df85ab0e3605b4080816107922d4c54f88d50336092c1ee412190ea12b4245849d069206944018b33024209f45c143b79dae0fdc5b3801d16ca046424b8cf306ee36fc12e82d71ae217942e788ff07f210cc21a8b39020e08fc1ce841d1eca12741a48f171dda035c1db819d0a3a37fc5998b03076a0efc2d5848b069a2e0c54f814d11aa03a401e420399e60ddc1fb8b67003a36fc12e82d71ae217942e78b6511fe0fe421984351672041c11f839d1372341420e8f6504763ddc0bb85390bf63c5c7768b691baa14241db819d154e14743598dff16da3b5c5818b49076615041da823d0b56235477a871b04050ece5b483b3178215c429f85870cbe1cdc10843f98e762d921fbcb6b16ce04b41a483f5086610d440184cd08c20ff41f281a51666094c112805e87eb2dac09681e7077b2dac1a481a516660b4417984d50a0213945c141e78912) (q (ReplayFast.packedGroup 6 0x5043b7406d9d360fc4109401b8046092400d80d4800b00145b740658296053201ec9b7055500ee61c8083047900760c7806c800b2d9c42180bf08523ddc00281ab16ce10cc2f0854913fe06946ff819d19e60ddc5b5801d1b7e0b5c01d8b69007a18240cf87f11b0a07944ea818f0f6201945b684f31db214e47b28eed1a0a09344dc880b01960a241888b210dc21504064880b0c1227940b88375092e041c01a86e90dc61bbc06f830b180e2bf4111808d0cfa20443b582b50b29032617f83c5068e23541d0871b02da04040b083c916a60cbc11e83af07be0d447438747019103ae581883904710326174894a817f00ec002819d16d200f40d28b6b0c121fc46c28cf316ce1cec6ff8377003a36fc16b81e513aa063c3d8806516da13cc76c8bbd0a723d947768d051372202c15b82ff062203ac37083c505ce3ddc2a08347047a235405f403b80ca2db419a8b67000a2ef40d58b6502ee125c08c80c90a9200d40b9867f038206ec01d40c996ce1cec5b24065800a06945b5819d16d200f409a8005033a2da40d28b6b007a2ef406480eb03562d9c5b28a43020e0c2c0bb83350c122794405873b10ea0a4415184c90a92019442c8361042e0e8c2c583c70245032601e8005034a2dac0ce8b691dae04d40028715034a37fc0ce8cf306ee2dac5b3801d1b7e0b5c6b885e513aa063c3d886e116ca0bc47bb811911fe125c0bb8b69007a18246e985391eca3bb468289b913ca0d441488e9b076a2f0461a8d8506460efc46a822d047a0e843608ef50e3606dc18380c88217160c43a4107892e046441140f782960c8414e409994e6091414b408593fe21b2002c0f716da041c04c803d010a2dac5538dd309d613644ff8dff19e60ddc4dc8d0500a21ae45b3801d1b7e173c0c7833509b61ec4405832909e63b642fe8eed13ca0a3c190829102e22f5c03d829d1b0a0dbc17c850f152200143708541023a0bfc5a481190cce1d046f5810b0ed2293a08ecf7709e614e47b28eed078a32ec46a83a10e3605b4080816107922d4c197823d075e00940b58e87032a15cc5428208820f2d9c0fb809901ee2db4194803d0bfa279408389ff086610d408e812d15222f5c4018998823b2d9c096822501ee2db41028501066a2ccc0838435086611f4249880307be25c4160410796da0cd443640f786920264042803d136e17f449b89e516ce04d45b581f7025a03dc4ff82f3166608940838099010a00f44db85fd126e27941488b67026a2dac09680f713fe2ccc21a843305e6089423e8b3f0926129c27684d70a0210f45208120820f0a4454884ad023a2eec185851315fa0a7426b808d031613945418a7f055d03de01e8099010a04d45b584d909d63b5c1a48b67025a11e425684a303ee3ddc04c803d0bfa27941488085028e26dc49b81b109b213943b88cf306ee26e46828051117a1ae429c8f651dda1ccc26989d5019a361407b8e0105e6063c1d883bb03721504083836f076a23541d0871b02da04040b0873b07920bfc5a9823d05d504d63b88b9901ed041e4db85fd06ce0caa07bc4b911c102165b3803d0bfa02645b28497023203dc4ff842913ca056404c8b6702ee2d9420f803d0bfa27941488c351d3603dc2148f7713fe33cc1bb89b91a0a014435c8d71010a2ce408c88ff092e22f429c8f651dda2f0409a801d1b7e041c11f83bb037236141c58c5f07e2060447f89b919e61a242cf8dff00e6374a0c0c213038623541d0871b02da04040b083c916a60c1c77a823d10463b5c18a80de82b32db410281350a26202c4118bd6826b2d941b280f796ce1cec5b240df85222f5c5dd880b056102665b4809916da2a9a04cccf3137234140288377013237fc45086b9034e063c5b4851d1baa2dac5b3801d1b7e226458186e10a120bf47b2803d1dda26dc06f896d05ea01140c087831d362b4c5538ed7076a0efc07b8cf31372341402888991606066c77a823d05f22d2207bc3a101ee2a9c76b8783058a00f44db85091eca3bb41a487f51486281c253883f0e023a1c2258907126a30e47818ef511aa0c1c18140f79ade2ce4509823d1dea142477683490d061fd41a689ff140e0c1c41f8f031d0e0fa206fcb6716ca107c5b4809916ce2a9c76b8cf306ee26e468280510d72069c6ff818f0a3a37545b5801d1b7e22645818d7116722d9447f8a13078a05dc45086e1007a17f42848f651dda070c11e83b3077e235477a83a1060e0d241a6409996ce03dc01e8b69025a2db40ac8433086a279419a85090502064c04c80df0a9200bc2b883df0269064e096821e81ef2da407b8ed7154d03de5b4850901ee13b442840f796ce04b401e8b690a1201cc5b285fd058a2fdc07b82fd1ade26dc49b818113ca33cc1bb89b91a0a014435c81a7032614746ea8dbf11320fac1dd834f19361b847b28eed03620ed41df81b301322c5c6c2826304b6133c11e8ef5035e0e841a480d7069a08941d88306836722ec09b83310d0501ce14082ed00e62baa07bcb690a122d9c00e88bb05022f2464e81e101ee13642198802836304b4372830d10b904864018970823b204c5848bd6817f0cbc0e5406d876a08a412140638ada0ee2030c8210c6900f601e8a3d16da01840378b6680c300f408e83db12160d245b581a5015202ac2a4889716ce12bc0968969066e0f8201ec34900c2) (ReplayFast.packedGroup 6 0x1c5b581f716ce001c5b5812d000a00940838a43191e0a0c140830116d100960038005004a2db42e188f1136e15144b28b650ffa00f40878783082a01340128b6716d604b40d28b6d15ea2f2414081cf03c200dc4ff84d8809b2da451d80498f460d7201bc00510ae0d7441488230099001e002802516da170c47889b70a8a2bd409585af16ce277442b87eb071e1a841498a6716d2001c0ce803d02ce1d8420781ff00920f4c01b8359013a04b40fb808b12a6295410a82d3139d00de0128b6d0b861fac57a8005071e1a844db88f116ce16bc0038167081e0a4c5b4819d006e1f340e880fc806f00140128b6d15ea26dc478816716ce00b42a6802516da2bd43f580050b860e3c09588f1136e1f2c03a81670129001e5b2800710e900962fe8b6f16ce009400289dd00aa097c0d2803704e226bc141835916d217742c48b0b1476269435486ab04462d4452286d7052d01565b58aa716d205c45b34037804a001402a817116d100962fe8b6f004a2d9c096810516ce00945b287fd006e170c4db810f00b22bd401e8005161628ec09387a303ee03da02ccb69004a13ac63c404d94b6141c56b4037804a00dc5b3805b00b20094026405996d213ac0d2812d000a0cd4102838700b2077c30e85ee80b700945b3803700b60094026405b96d207dc0028a3b09d6069409689dd038a0cd4102838713fe01641ae81df0522095c14e80cd03f605da026c4eb18f100de5b78b67006e00942758c78806f05c45b4402596de2d943518b6716d6002400289dd10ae2a9c5b48b0b14761c845cc8b51004a04844478af3101a00dc402807504ce2414234402596d62d9c0268b6b004a2d9a026c04d0752247c0988343130603240a74049806e0124016404d8012001451d8b6517322d443fe89dd10ae00b403a8431103e24144fd87d708f20d7414e813301350096004800514762d945cc8b51004a1a8c3fe89dd13fe10a41ae802d00ea10c448287d7103a0a7403c813911de2a2417b402380123a6c4838d6f16ca30e408f80230492176c613400996ce107c5b38b6f001217fc2fe8363011a2db2004cb67011a2db451e8b6d16ce12bc5b7800916d604b41358b6513b21a8c3fe800513c2013415485bd062e08ac32e8833029a0a0c22d8731137e26c42c5831300b611b40c483ef014628bc15c82ad0e7209a4530820716d2188c0b5404d800a27845b384af16de00245b5812d16ca276435187fd10ba0aec23e89ff086601343af88290f0602040b58b68809b2d943fe8063009a2a9c5b6404d80122dac5b3812d16de12bc23e885d13fe1e0c414875d0eb6124c15d8b6d09d606940028b69161617743588ab701fe14d412b816f009a077c1a18059096605fa004cb67001201bc51e8b6c8013018400485bd000a2db44b289b711e21512030c60916de2d9c553817116d10026004841f16cd00e665d8c390229009e02a800480132d940048b6d008a2d9a012cb65064e1b2c044400996ca18240ac800513c20024012874a80132dbc5b286a30c120cf40138b6f083a10a44ff83df067a2d9435186090fd605645b384af02e200b45b4803900fe01840aa8a89150a1b9409787810e9a065c3ab8a0705720bec4b1836909c6130400483ab01e900e65b38b6f0c1205c45b484af083a10cc4ff83df16ca1fac0318783007204bc23e85e10276281c15c8344804f2d9c1738b650fd60564257876f0d1e1ed43958027135604443d1836a80c300144f0882d0c12299c5328783177e155c2b6880f00c104ee0ac84ed02bd00e65b7841d0f0627fc1ef833d16ca1a8c24c849308ea20a4511815509da0ae41b8840116ce12bc1ef833d07ae04ec01c8549009a05fc21b4173850608745b4415982b2107c5b3415982b22db45b3808d96ca1ff45b78005108612bc037839908fa2cfc5b584790d462194199808d13fe06941278b6915ca0a0c58585bf0bba1e0c4d2856d068211542c74159947a05645b5817316da01bc5b3417796a2146a044cb65000a0cb4044417396ce05645b58c0116de05c45b48aa682e300144f080df124e0ea20accb650ffa2dbc002815916ce09ac09685fd0dca05cc5b78b6710ba10cc0968b650dca17f415d86a30ffa00144f08171022202043e8816b16d105c65b38b650ffa2dbc09684af08fa00144f081f704d61b940d285fd02b22a9c5b480df02e22654419417396da170c57a89b711e2062c1234171800a2da451d8b0b0bba278409685fd0f0620a439c875b0ebe1d741638723156e0a7412b884f106208cc14b84f5131e09920b5c12d043d05664ff885d16cd053600280e5073d051e7b28901028d052e1e28cbb13520ebc08ac3ed022a052a0a0c3a1028104d60a2890711aa30e454f8ef514f204d20a0c71b060e050209ac3d1190a06d409a414b8b562a7c0a3c71b02832d4c09ac16d0792058408040dd920e3bb406e412382460c1a01dc03b1de900ce0198b6682470fa478140dd824603747768ed716da23540cd827f1781048e76b8145120e3b5c5b688d50336076429b41218ffa11aa044c0890435047e61c83f3075d04765c289d7035d00ce0198b6e81bf001401682e481ab0014016860480f31ff400289dd10ae15b408880790ce21b2c468811f06722d42040c081067d0326156845d054902fe20e8aa0811b0ccc037845681071a8c57a883d0826))) (q (q (ReplayFast.packedGroup 6 0x4fc592400596ce0d240028261014e0694561828504fa04b41f3818d1666089402c400596ce003c002801500260362005c4291765001600783570152004c006812d034a00b409681a50bfa00a40078357015200540098025000a01840318429001627a458589990642049c070894680172da4039821f16ca002c00b402d96da13ac1ef80670de60b2c4f68225008100a60d2800f06ae00b40548015002600340968005006a17f44f08037035a0b3c1278b6916ca0a0c2ee86e50caa012c01482508097001400780a9002600341ab8b6d09d60f7c165837f13d900de0078015002601bc58e8b6c806b003c054890a801f001401a8349034a04b41128037006a003c00880d8806f1524555847909ca1384256805703da0ef201ac349000a012c09681a5004a00d4257805f006e27fc42e4037806e06944358433086a2c7201bc037034a00b409685fd0096001402286e503160154055854903aa129c5fb827300b500d60308063085210cc21a8549100600d400b84eb07be1bcc1c983d68053062c4ff885c802f04b42fe845117ee001447889b7002e001442b81a5005a04b41ae818b0fee2da41128499167e1f3c02884ad04c6096c026401780aa00a400b8b6880c70014096806110ae23c44db89e110d6134c0ea89cf006e144c208810d0b1610643c18a5f14ba12a416f406190ae23c44db89e113fe118c04284d303aa273c289810d14a6106435d84aa80bf04b45b280350a92057202dc2c502e6095a02ac00511e226dc228845717ee2da4070822e809706945b6833d09d60f7c3798aab01560f5c1c98004804b0d24012404993fe288a01ac0ab16ca097c4a080350906055c2af40258096016c02a80250852129423c402580b6015406380bb016e02d4025804916da00240d28005017e2d9c02f8583025211e459f8b1b13fe10cc5b2880303162f5412782f512da2e7442b8017114a009202dc04b044a2d9a02ac05516cd01665bc855115b9015602a804b001206940028059009601245b68009034a10a421984351006016c0048433086a200c02a825b153629044b8405b8f9e144400b8b6880b31354272805703da02bc1de40578012069402b825b153629044b8405784b209f4556805e804b00945b4405580120694599405189da282c26b8513038d01365b68bd51596281c0e382b90a26307c048403781b600da025c009025a2d9a024c009009210cc21a8803000a0cf41ef83d7072602e2024c009034a21aa020c0b3011e02b402f8bec800f00cc003403d85ae173c31f87490e8900be098802e80732db41f181248013118c0048b66806f2db400288f1136e0394073822e805b10741fd4029800a325c20c402782260d52012c4a70f06141c3fa402389d205f2004c00916d6008c76b80171eee00a41a480050bce33cc1bb80071b7e0b5c0bd89b91a0a01442e78dff031e2dac037839d16d214746ea889916063a6c04380410bf61fc40138024805300142f38cf306ee001c6df82d702f626e468280510b9e37fc0c78b6b00de0e7400b8b690a3a375444c8b031d36021c02088431eca3ddc29c8b651ae223fc59c8a13047a04740a086c51b0a08b2013c2f9169100965b4819d10863d9474d80050bce14e411e811d02821b14206848d166627fc27684e505c201941bc402396d6002400b8aa716d1005e00289e90bf62c2c0c182910c0a0a3c2c487a306422eec4578b9c801700144f488570bf623c45538b690306262430284f5082a1624024400996d62db400588431eca0022005c5ff0c120d8a004c00b16d60014405800910ea290c5488300801333cc1bb80071b7e0b5c6ff8d05137201443d885cf031e0a1c3708b6b00162d945cc87f1101600145858b6d067a0f7c76c8f770a72015c302828f1b0a16240048aa716d9002617f83c50012291478b802313fe27ec4358a0d06221aa41738016804700145858ed916da3ddc29c83010642231c00b4009800a215c5b28b990bba2c2c5b684eb1db214e44ae807b075a22fc2e482b900fe066400487a30b663a1c78b814a802f31dc74d8c3f0071002e5b68aa716d100265b287f1150a08dc29d857303ae0a5a003c00716da00242ff80050bf617e44f48b6b16ce04b45b7825308ae0a0c5b48943161617742df89a50d561aa40de4007801217fc0038ba280132d9c5b7800916d604b40038225000a27a40058af510ae005c5b48b0b0b7e0a443c183bd038e27fc414401796d606940968bc9026e115c0ee81e10152005c1aa8aaa801700245b78005000e2dac5b6837d07be06942758363067a02ac1ea854907261372004cb6f16ce118c01e8d85004603540168037004e37fc52181070232125c0048e9b000a00944898e8719e60ddc0f2856b031e2cdc005839d000e2cf47b28539005a3ddc5b685c31dae1fac78b88571a0a26e44f48029105a03b448383b50f06012c0d181c70c8616ac57d871b02da04040b083c916a62a7c08e823d187208c45418bf880473614011403d81aa2da201bc00513d20532011ccf31ade0f040128b6d16ca06740038083167a3d94005800512263a1c0168f771dae3c5c0048e9b1a0a035407c89b913d20bd41058dd5073a2cdc1c2814d053a0b5448383b5034616ac0a38a9f023a008c20686a71bfe10cc06c402596ce118c002833d07be015c06f8b69154d001e2fe8b6f16ce) (ReplayFast.packedGroup 6 0x6401380191342007c5b7800500062d94011886f16d2067c06540278a7600945b688fd107e0b0c3d18388804b26845b780050bfa000c5b283e309d601f4553802516d22e6440580cb05860c643b1836d15560dec05284fa80332dbc4218b6f003206745b485b900062d945cc8027150a1dc40d5819f13660114438801f0bfa0dd429d89e5101615d4211829701321e0c59085d7017a034430784310b161ddc2f985490a260b3446f8383012e28fc37e83108033000c5b28b6f0b72009c0228871003e21bc5428029004e2dbc437800316ca1dc42dc8b99005a20fc0018b65150a1dc44d98871000a13b40158acf0d3e0064217860f0a76202c37b8a7301f500b629d8b6f003e135421a84330b720a5c1508aab12621ddc4f7858b074900a65b485090e6612343fa89ff0056010c2534027803e2dbc5b683e309d601f41b6802716de007c01c88710bfa000c5b281a913ca00a426482e90edd00a65b68aa716d22dbc2dc83e3101614ec275807d06da0eb401c82b91306013c168801113fe09ec5428237173202c41718575052e0a7409f8198804f21ac1068433086a0dec41383d6803f0d245b740198d3e1b9c4c54015895a0b640038dbf05ae061c5b780051bfe063c1ce85410a3a09d47438e9b0eee1794682815b113236146cb8b03003a32f448388d5188a00ec0a0400380062dac0028b6e8007000c5b3400f86960c6a001cb6f003200cc137800300e202841a5806916d2022c40583e7007e2562001cb6f000610d439d400380060f9c01940038066005443b8b6f003209bc08c803500060a0c4058b690e66035c0ce850913fe10cc2a48b330fc61fd417e8827006200bc14d89710faa05e424b815102922a1458a400380322dbc0148b33006a00cc30a826f0232279402080150ee200a40138b6f0066006430a801f002a21dc001858b0b0e045c555854909da1ccc00782d080072dbc0028dff000e36fc01980030032341447282d708c62e646b880f30b9e063c3d8801513ca21bc7b28b330c2a007c76b88770a723ddc776826f023223fc0168d85197a08e4370803711720ed41df8a03000e03a45b7848b006a00146ff826f00620294017897107ae27ac20188d502823bd411e80cf032203046e981e30919009e0238463002a1dc430a8b6f00320464019858b0b0e162408b80990a920b444e78513004d011e0848b6f053e152424b876e80832da439980d70a1212342198549104e00c408b89710b1605e43ed82110432074c2a38150806f2dbc555854909da21fa01ac495183900a65b780330c2a00541378119033a2da4014829f0062029408b858b13ca1dc44ef81091732280c0e08665018100b60788a0280532dbc2a4873a804f290c5dd401f96de00640198025003e02942a4873a803f00cc003801916de220c5538b69004a0f8c405861507ae27bc00f8295130613ac03e837b055a0dca00fc3e3022e007c368402587c62dbc05080690eaa0e441eb401596da00cc03e8b6f07c600941d3801909d60afc01c8615002a03a414d802113060dec0198b6f000e220c4b782ad104d00565b68aa716d22dbc01983e3004e00cc0038b6d09d601f433083e3004a0dec4b780a50029009e4c18117003e162c4f289de80430294017401f814a00c4137807d02e900661a48b6e8007000c5b48b6f0032266c01985e3131204f42c5801f0cba2dbc08c85151616094424b873b0d5211f44ff8a911469007e0038b6d11060f8c03e826f007e1ddc014882702e9005600a8c5c80332dbc002800316d200cc00c8997134624142f1813d101618a40e6868d020629ca00cc4630c2a2dbc0018b690066278400c856500ba215c5b684f5069213ac263401980061854019811916c6125c5218b6913c204f42ee880b16162074411830b06ba162453980530d5d000e001819d16dd000e08c8b6f0a2a007c0018007013e00cc1f1807d091609bc5b7833d063a13ac25080270a0600c405280c1012625ba001c0ef01d203c442b801913ba04640198b6d10ee000c2768af1004e029408b88b9005e162c14d86150faa0c3c2fb8479167e236438b8048803f00cc0038b6f03d21cec0198b6d10ee23c40108119003e215c4ee89ff0e1e259401a81190066045c016830f092e11f201ac027006a00b44388575092e1e0c20a882303ea191a001c03316da21dc47880ef01d203c442b89dd02322b3c24c8b3f0fb2208c25789ff1442299c38784150006043414d88710fa9008601980070232007c42b89dd04de13b40f58661004e01fc5b6829f022e22e4478887715da2bc42c5861505b600b443889b3061e17dc2ba854508f22cfc46c8717089a10544ff8a23100e1a5452785d9063d007e4908b6e803300cc003826f0232006400f802103e62d0402380f101c613b45b784eb09ca13845b68877159e1f640198b6f0866209c019807704de0f9c01f80c1018a030c085403596de13b4019886909d62db443b80450b4212bc08c80f1167e2b3a013c00704de2dbc01a8aab0a92009a01acb6f00e20d5c050806903de07f426b403396de00260028008805b00fc3ea803304de125c08c81510e8207cc0ce8b6e805713b427586d902c607e2014cb6d068600aa012cb6d09d60cd41b64015802200545b785490e762d9a00bc433086a15244b5829f17320e92007c51316d2279435580cd0342)) (q (ReplayFast.packedGroup 5 0xc00783e7001a0d242e383cd014a152416880270ad2002c0d4838d0fca0ba43b74001802e00240018f17000a37fc003800f1b7e3a1c13a83e70c36003468288e50692171c1e689ef014a185c2a482d1004e144c05985691d3600540cf81a9033a31745b48dd30002202c008846309f20e4c1bd83fd00520a9c7bb8eed1e023b5c29c80191732004c1248d850dfe05a401e806b0a8222640c78d6f026a32f4075401996ca09bc08c803f092e19e200bc00f0c22162414f8009000600342a480270ad200540ce852516d2202c4ef80170d9a231200bc0090c520c4200ac00b0011003e2dc800880172dbc1a480151ade2d946c28b67000e36fc1ad8b6f0006003478b83e7000a37fc1e683d51a0a02940b48cbd0a920b242e7839b10d6134c0c78ed716de002c7bb83930a723d9474d8b6f000a37fc776800f06f62da46e98f011132150407585ab010e1c6c46a8a9f16a6059408083c902c100565b78b6700061eb2009cb6910160a5c23282cd0b0e2ee2008cb690ba2050c357400d8012003400980a10835000e5b78015000e2dbc2dc801f0032118c008800316de034c3b88b6d0072009440e400380062d9459e8f650a723a1c30d80051bfe36fc6b782d905ae341407985cf031e24244f28eed1eee17f45cc8023003a1ccc6e98027008a3a6c59b80291dae005c6b780f31b7e22646ff8b65005603aa00bc907028a068c06e801b07423c0478188fb0e3626140b68ad3020230e40b08ef507922d4c091802b049500565b485090022007c00c8b6f000e0b4421984351262100c1fe89ff00062d942318b3d1b7e35bc16c82d71a0a03cc2e789e51dda3ddc13a85fd033a003c1a587f916660084098877716da3b5c112858b0ee21db45bc8ad9002e14cc13c826d042237544f581530116005414c866b0cad00ae6c28cbc80373b5c6df8d6f05b20b5c68280f30b9e063c7768b65120e051406e81411dea30e40e4801b1b0a32f2014c2d107ce2dbc275807d1122046c156838106e5009e5b78b6d061221aa011c5b9101610cc21a8827003a152415080691592205200ec29f0eee162c1d2401196de09d400f802316d20674007850901ae1a9c00880a5026224c40c68225072a318200ac00716de16e40228e9b1d0e14740028dff1b7e179444c8b03120e063c30d890900da14e47b28015003a2cfc46a818b03e20502011c9dd003e2dbc2dc8023004e10cc21a85491262209c1ca8068804f2dbc00f82d10a12007c5b785b913ba008c0138b6d0bfa1dc44788b0b10ae27744c0813d0b1213d42ee880b082a29cc46f402785a222441cb811a804706143bb4019803e2dbc2dc800316ca) (ReplayFast.packedGroup 0 0x2dbc5b380010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00000800000004000a000000004000800088024000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00000800000004000a000000004000800088024000020000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00000800000004000a000000004000800088024000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 74, 77, 87, 91, 107, 122, 157, 159, 174, 207, 229, 231, 234, 242] 0x404a00000800000004000a000000004000800088024000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
