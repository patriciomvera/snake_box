import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c718a7)) (.fork (leaf 0x20220438861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb6565234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722d44a835) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc6d8623e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x111197) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbf57723a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d239c728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10218428821) (leaf 0xce595242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c53867)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba56d236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161f5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d638c5586b)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1141df)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc59833) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2744888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10815d) (leaf 0xc357f23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x112a23)) (.fork (leaf 0x14227c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f89d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb8569236)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c23827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x10616f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc8589310)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f43a85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122894)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1d239434865)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234467851)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbd5732e4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x121812)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc4d82302)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4561234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1101c7)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x11b806)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ea2d452895) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1111d3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc758730c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf61d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12e25449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee1cc33863)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbc5712e0)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcb58f240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1a433847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x18620c21803)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x115195) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1422744d88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e42c839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a16f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x120890)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xf21dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762dc59893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11e88c)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239462865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39833) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd159b244)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11d80a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da39471865)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcd593242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xee19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x106a0b) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b4758ab)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2022043c861) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10f1d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc758723e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a432829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3ac728e3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c69897)) (.fork (leaf 0xf61d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcad8e240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c23827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722844c889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10914b) (leaf 0x14620c11803)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c6786f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8d6a236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1540e815)) (.fork (leaf 0x15229c52889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x120810)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1a433827) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021f43683d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd0d9a244)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1b235c6a8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121892)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15222414809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1101e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e25c4781f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4d62234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19426845)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1111c7)) (.fork (leaf 0xda19431845) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb7d68236)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ea2d44a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x10116f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc7d8830e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d63346588b)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1de3ac738e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x122814)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863)) (.fork (leaf 0x10e1b1) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436869) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12222408809)) (.fork (leaf 0x10e1a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f871) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11a804)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c658ab)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc9d8c240)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1101df)) (.fork (leaf 0xf21dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10215d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11d88a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d452835) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239c718c7)) (.fork (leaf 0x2022043c841) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a62256c77f0efa11d224bc87b16a221fa23fc95512ae0b1a23ac88b110a0b42236ca9d105e27f443b446b87ce1422227c8f111e60b42224c6c312ae1a8a220c10902160b2221fc8ad11620b1a219c87d153910567a48f5886370c6c6c444138636361a208c31b1b09103e18d8d82881b0c6c6c042ed85da3282205c2ed193d10261768c9c880f0bb464d43e185da3262179c2f319250f7e1798c9087bb0bcc64743db85e632321ecc2f319150bde17b8c7487af0bdc63943d585ee31c21e8c2f718dd0f2e17b8c6c8793002c63243c3860630421e0c303181d0eee1818c0c87730c0c60543b585ea2fba17dc2fb17bd0ea617d8bdc85fb0bf45e8430585fa2f3a178cbc1060a0bc45d943a5860a2eba1c5ca930fcd0d1e54986b4868b2a4c305433f952e173213aca9504e90cf6530833b8ffa264a19cc3bf070d0c866cd8d9d063b1ffc54e431b9afa00046bf431183622a62187c0fb00560402186c9fd15390c2e0418078861325644ad82c685ff27f44ce42f997ce2fa4047c609011e2a7a17bcc6905b631aa179cc870d923222177cc7715ce31e2176cc9505be325a175c645153506a662a8c5315be30aa075c0eb187d002e0058c4f187e0ba400583010606313c0d48c011822308c005830305ea313c0d48c51186e30e46158c1f181e0c245ff42e9982a2b7460b41a9987e2fdc5698bf880170c2c0d4830318260c0460282ff17ea0bec5f282ed05d60bbc17982f705d2002c7ab8f5516e9002e0058b8285d30ba45c842f785ee2e6a179c2f317510bbe1778bb885d70bac5e442ed85f22f5a0d4c30306020bd417d82fd184e30a460a8c17182230046018bf717e22f7c5e8830d05e20bb45d88bb3175a2e840d48b9e861b2f040778bba86170c0c18082f5187630f4615830718463044601830997de2f9c5668be8860f30ac60a8ad9182d0c161828b9d05aa2e7a182c2ed17410c0e60382dd18110c0617a82ff17e50bd6180830305ea0bc41768bc3178a2ef45d88bb3175a2e840d38b9e86070bf45e9430185f62f8217fc2ff05fa0be45ea42ff85f62f8a17ecbcb00062f3217dcbd905b22f6a17cc2eb05ea2f1a175c2ef05d62eda177c2f305de2e9a179c2f705e62e6217bc2f705f23d547a98b7285f3002c5c042f785d22e3a17ac2eb05e22ed2175c2ef05d62e92177c2f305de2e5a179c2f305ea3d4c7a88b7085eb002c5bf42f385d22e32178c2eb05da2e8a175c2ef05d62e52177c2ef05e23d447a78b6e85e3002c5be42ef85d22e2a176c2eb17260bb41778f4d1e962daa177c00b16f10bb61748b8685d70bac1768f4f1e9a2db2176c00b16f50bae5c482e9952a2e12005ca9116ed00260048b2100150b9e0048b1f00150b960048b1d00150b8e0048b1b00150b860048b0f0015001e0048af7001500160028abd000d0b7e0028abb000d0b760028ab9000d000e0028ab7000d00060008ab500050b6e0008ab300050b660008ab100050b560008aaf00050b4654b8a9315510b2654a8a91154d0b1e5498a9715490b165488a9515450b0e0058a8f00110afe0058a8d00110aae0058a8b00110aa60058a8900110a9e0058a8700110a96541800a854729d400542a194e6002a14bc93500150a5640c80068527205400342919022001a146c80f000d0a2e3e8800285131f3400142878f96000a142c7c900050a0e3e3800285031f04005427f8db2001a13ec6d7000d09ee36a800684e71b3c00342718d9a001a135c6cb000d09a6350800284cf1a7400142638c66001a130c631000d096e317800684b318b400342578c52001a11fc627000d08f63128006847717c400142378bde000a11ac5ed000508ce2f58002841b17a400142098bc2001a102c5df000d07de2ee800683d7176c00341e38bb2001a0efc5d7000d07662d38002837b169400141af8b46000a0d6c5a1000506a62cf8002834f1674001419b800e166c0024187800e16640024183800e165c002417f800e1654002417d800e164c002417b800e164400241698006163c00041678006163400041658006162c00041638006162400041618006161c000415f80061614000415d8012160c005415b801215e400541598ae600220abc571001105562b7800882a715a400441518ace00220a7c565001104ce2b1800882631534004412f8a960022096c541001104ae29f800882531354004412789a60022092c4d10011048e267800881f30f7c00440f387b60022078c3d7001103b61ea800881d30a3400240d985160012063c287000902c61428004815f09fc00240ad84f60012055c23f000102a611e8000814f08ec00040a5846e0022051c233001102860b48004813f059c002409382c60012048c15f000901de0ae800480eb056c002407382b20012037c157000901b6099800080d704ac000406981620012033c0af00090196056800480c702ac00240618152001202fc0a700090176052800480b7028c00240578142001202ac09f0009014e0358004809f01a4002404d80ce0012016c065000900ae02f8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x289c550478180122a123bfca1f15411c5e3cb8a9a8aeb28a45504501944a2a821eaca2115410eee2808aa0868f0b642f942fd8f322a6a174c793153509ae3c78a9a84cf00242ba4147828e09ac133834681770f5405d8c5d0352314c62a8c5f0d1630fc6218c2f05fa30541758c1681771c5c1dd8c3f05d21c5c05d82fd186230641dc86c305f20ea418286e1074a2eac5608bac85d330ac61782e905f902ee60a80bb182d16b671e85ad1c7d1df654d8791167a1e523bbcaa114c61cbc317477181860304162474d8f46181c334470d99ae1c3466c474b89720cd21f8c3f105891cee4ff873393ba2d5c4ea46e18dc22efa1ddc3bb188d146e28d8f1c8e53146c78d47178776312217cc2f917d51b0e3618bfa8e2b3bdc5008ef88e2705040508206836b0b640da47119a4e1dac694470f9c7a23d471f47099a4e1dc4694430f861e0b22383cd6304623582382cdef111a37c237ec90115591bee1c38ad707211be64f486708de32a7c25c86ef953e0e6c199469f88ea1a7c16841b983722a62374ca3714622ab2325c38d160e0e1a2d4ca050b8e27522b7c2530a4e10621e4c2530a2e10621e0ca25115e2a7a118ca9b04621eec54c43b58ade2a821bbca990d8e17621adc03303150d261bb88f5153d0c1e37a86f7058d0c0e1f6849308310c0616a85a885ef1bc437482c685eb0d2471442f388a6138a177c81f13ce2162055c06d01560b12176c6c10eca1d6a082c0ff15a20412075c35b06ae2aaa005c2ef0dde0bb417982fb190a0bdc1e083b500160bd4180830318ca314c6338c15060e03ac60b8c550c962fa2075cbef180603ac60a8c5301ce2fda075cc1117fe303c6128c3701d6312a1dac3b5183e0f240d48c3287830f240d483c1186e31340058c668ddf1b4c65742ef998232fc37782ef19611bbe17d8c8107be102c1ebc6d319590bee1eb86ef0776313417d83c118711bbe63183bb188e30fc6308c5515c2314a1ddc2fb186a30cc18382fd85e2306a17dc2f1076a3082178c3bb0dde1be417d82fd0dc20bc237cc2f917d91bbe3618bfc8dc32eec02c8bbc8dbb35bc0038d708db736a40028daa8db336dc54e88231b711b5e73c83cf1ced14a677689ef1ddd146e2948f190a363c5a294c52915411b5679c82e71e750f0e7a080091e850f061da8c2507861b0c1808c00876b0f0436a82f907691b563618bfe8da7328c54d86f919491b461f284be8d9f1b1c3d9875e8d9b052c0df81b88d972a640e1804b095d086e693821b1a511b0e5fb809d17f11ad66298c550d2e1a4416846b39bd237fc6f18dd8807f16d4548803e8d5b1b1c3d984d4836b021403c41b1953206c403981b48d570b7416446a587de092c21146a1954228ec38f8a268d3f1f7c42c469d8ece1d9423a467980020a6433c4699953a220443d828d0b760b42327c88f0c9d19e612482408ce327745ac89d68cbb26cc4ce46599d96117c766464f912a0b42322c8b50bf617ca31dc81f0c6f279c4ed4635953e18cc5ae88dc8c67235c54f46319c7a38fc1af8907153d18be5508a1f16ba289a316c05500b6080a282c505154118ae5508a61129a287a057c34b015e0d3a314c945128e0b1a313c68505a118960b8813d827a06fc0c845c7905620b416340598b8e016454c460b892a0fbc20c460988aa115c16445f188020ffc16245ef8922126455545ed914222ac16845eb953e236c5a688dc8bd3236454f45e78d261a5455645e5934e268c4d089a505a21a342f1c68f1559178676589a91d99177e482890905a1049e00181db024e01c22eec2031592081a2edc13f09c517663848a988baf115c09f841e8b8f171c54e45cd8d321a6c55645cb8bf61992294cf171e3214a451f8a9e8b9311d416887d510ad16fe54d87b50e5e1e522dbc7a70f2116b647d88f905a1169e293832a8b4b1ddc55645a38a46287a2d0c951129e0b1a2cfc82510a1167623a88528b373374679458f8d8a163a2ccc8df153d15c61f385708b2f0a0c14488508b2b098c12d86628b2711945554591953206ec57584ae8b1f298c23f858d932e2d444cd458b8a3e214a2c4c6ad0d45160e44e858285c73c041718f028b0f0fb4283435f9c7a0d7c71f45859d963b344d989b505a1160e34489388b033844712457f9d0a0b84743457d940a27822bbcf230aed15ee1f685008af31fcc16845478a8e3cb22bbc5471e55137626e8a9e8ae7296c5298aac8ae3145c283456f8a0e2bd427f456b9532110c21d81b68ad3253453186c10eb209fc4cf456794c61b044c945658eca1d822b1c86d10ca214a2b0ca5b0f7a2a12149c7f3052626545b489988aab18ec2f9454f8a2e140a2a6c51d0a0913761978afd0661123e171848e89533b2c22c8ecc891f123c22884a909b914a678b85291e31152e4408b2b10fd15264288b55109d151e79382e51e5115164f6881f0dca27622a1c7390e6e0b1a291c8b90a45150639a8733058d14fe11b82c68a7b27643728a9a8a63253419e4523916e0b1a0ddc1bb1531147e44388891559138e20e8afd083d136e48d838889b32a7443c8b5510ed135e48d838e89ab1cbc531875689a727b436e8a0509a3207c4ec44cf8e5e2a82264c5031541131e40e84c18fb2214225fc4190842024c22a82c889770b6c35586e10d4512b625687c289730d741ac82c8896b282450584af836a)) (q (ReplayFast.packedGroup 6 0x62a46dc19311b306fc0e182c891af023419548d5877e0e4a338c6e513da19c2467c2290b7d233601c81c3031d1be637286f89197089409b818a9193191c1a343ab8756245454f48c7855a0abc16248c59292252c163476d8a3e1db423a48c3929223063fb87d0917f0a2c1438992917b392c726835f1c62384c70e48bb843207fa455cecf0d8522a67538eba881f3a64736840e9093390c72b481b87b638ca40cce191c65205e70c8e2c902b37d470448138642377a408cdc91bbd1b766e48de48db31b7436c480f9a5a3502406cd2d1a8d18863108d169017340c68b48099a063472306c60d19e50f2e1e58cce900f32d46674805879633223f5ccb519911c9e3838ed110363ae2383c6d710363af236bc6d70e0e206474d46d78dae3aa2383c6fd081e205c73746fd8db6205472c46db881a204c722440d87b6204471743db87b6203c70d43db8752203470543a987521c1c6fb43a986421b6c6f0432186420ea41ed840d1b250c861908dca87531b541d4880b1ab11b5636988091a851b4e35b88071a5d1ade31088051a31188631087271a09188630686fd19e918361f086d319bd0f861e583e119950c2e16c830a87970f641e58cb68b07243c17085828bab0f3c496458f82ca05842c745d192661faa2afc9330c19157650885d48a5329c4310451b94fe24ba265ca7f0ba10f4e53e86b684f30f4c13c42b387a60aca022c4cb0089087e2af821e875f15741d740418aba0102178c2f110910c161788c43060a1b5462d43d985e20f642948c4485c70b8c28d483585c620d2418c8311069229e7648edc914b3b1c76e48a19d923b6a44fcec71db522767508eb4912b3a8475948819cc6104a43fce3b1ca121f671c8e5090f738ec72748799c72393a43bce111c4d21d66f58e0090e737b470048719bd6380a437cded1c0521b62048dd48637353418d486b9a9e0c6a434cd231a71219e6928d3a90cb33ec687486399fa3442005c00b19d5217e0058ce89093310c1ec42f190920bc460e4849983230c21e1cf310785102e79783c287bf3cc479a43d79e5e3cd205dc0bb19a50e9605d8cd0801702ec0058cd485f70e9465c40bb90920f5c20583df01760bec6414849874a32f241bc3a519750f0e79983c28a8f3c942a3451b9e2a146a41acf130a351ca6788872890673c3c39442e39dd60b8a418cee905c51b8677386e0905f3b9437046c39dc61b0a414cee10d85206e75286d790323a5a209ce750825104673984108aff39c42bf86d71cfd15fe2bf8e8c9033205c40c8e6b0dae39ea40cc57f1d11205e72a88159c82204e71588119c2e203e703880d9be61c1e6ee86db8642371a204cd990811101e6cb840687bb36541ee46d99b220f6a190c40d0db21b6c6c783211b3d1b6e36d8dac8db31b646dd431b9abe0c6a1e8cd5d07a10ee66ad83b88dbb355c1d4440d9016103436e8d550e0e359236ec6dd1ae5202e69f88099a56201e68a88059a021c9e67886fd99b61b4e66383e1879632ca1eccc5906090f2e36a86d307c20f6463d8c5707951b4e3698ca68dab3104294cc1918590be65d682f8882b2eac17c43c3882a0f0c36a8f3e87870f0c7a34415882a14a436a8f3c8a530f0c7a242e385c63bfc2948ef485c70b8c78446e18dc23bf42948ef28dc30b8c78346c38d863bec2948ef08d870b8c782441388261b5c74144138afe3a42208c4110dae3a02208c57f1d1d103e20786d71cf9103e2bf8e8a8813102420783211b4d103e36d8db488131b646e14407880e10241908da488131b6c6d944078db237021eec3dd080e0c846d144078db636c21eec6d91b7d0f6e1ed83dd064236821eec6db1b5d0f6e36c8dbc86370c6c1ed87071ad90f6e36e8d7a87a3104c1e887071ad50f4636e8d78877310441dc87071ad10ee636e8d768753103c1d487071acd0ea636e8d74874b0e9420480bb18fe0f721d2c6d319550c16182840707b60f4463e43058da632a217cc3b90d860be41d48305074a1b82256c94b0d5e1c9c3514007800e12b21e0c5190a56149c1e0465d903e2a72318ce3d1c7e18c437e45f78fe619722f9c2d90bee17ca2ffc2d90bfe17ca401c3bf0c9520063a8874f13250b9e1738a8080f30b6404080788fff27b426843c7878e0e32322c671153904d616d83eb027204d22f3c2d90c89161e55085170b0d153e2a78aa08b130b6c2c445db88ae176a2f2c9a11346179c2f247f585c223fc49c47ed924e02e41c7400980122a122e5c0091509158632085ca8aab0b642aa453d8012158217fc55b0a7909be136826f05fe2a72224c2db08911f9e1a78b0306a11f5e1a98ad1069905ae16f8457029606fc09f816a8fab0634571818e8fa7140c550454b8a962a72059c2dd016513fe27f8aa08a0f141c55047c3800e1f0a385c70b15310cae1958a9e8fa300043e947cf800a206a3e6c877153915b6173856c8f2b1e5454d47918f222a6a31cc2dd0c711f2e46e8a9e84830004120461f813a2a5c30f47c991b62a7a3e3c2e11271125e24b8a9c8f8b220454e47c190fe2a723ddc87b15391ee616d8134865b0cb454f432f865e2a7a199c333153d0f8e17083e286630cc454f479985b201e2017c2d5005d06de0db8a98851f0014147479785be05aa0d9c1b3153101c600180708d470b6c3514239800e08e23c9c2e715011e3e5118aa08f07) (ReplayFast.packedGroup 6 0x1f42541c7151505273e38a8ab9143e37fc7078df9139d0bee20a8cc5153232c453982fb199a33824dec71513791c1e55c8a1f05f2280420a87068daf2ae450f841505f2280436b8eba91032ae4440440f943e2ae420748ab8e2a22aa414c71510512c8620a8a1f15720be450086d71d8115fe55c857e906f105441b46d994021b62190c41514020be41908de487bb28041ee46d3882a0be43698d46880f2804203486d940221b21d2c41507492c7e20a82fa87970be420a83ca8177105405d43db85f2280420a83db1c59204e17c84151402204a310c41505f2188235bc41505f21ada206c2f91402105420643a985f2105450083a91c11201617c841510091b5620a82f90da92c7617c84150da63502306c41505f218321f0c41505f20f821ecc41505f20f620d4c41505f206a2432c00b10c9218e00588629037105450082f9103520c638a883085c71c5417148358e2a20d2370c7150dc120be38a882e913b287c44e4895943e2252208cab90821104e55c8e6508252c6e50f8e9c962b287c74f4b0f8c82190c16347e592321e4a12ac7e504aa2a7a586c6410c860c22584c2c504da0d2a583c2c90c12094420d404d831601340c84b05953e094c1cd832a96070b24304824f08352c06168890b0fe62662512c7f914492bfe45988b5058d2bf6258814d06212a1e51c8a8695c32b8405882c895df06cc57781ba95ef00ec11288de95d72a7c25c84dc95cf27443c84ae39a4e08646944ae186c60dac5554adf85320a7c1624add95421cbc532877e95b30e7c1c64ad794c61b1c3af4ad5953e0e7c26e468b98aa1a2c6294305953e38541af830495a7242c49e858c94ff149c53f4ad1873e0e3a566c7151d8a2a044538835105e2b262a388330aee2ada563c75916821d5a561c9fd13261fe456042f18f6a1cb41784ac195762af618389d49577207441082c693b7207c4ed485f93ce277a005c41510be002c5398cc280170e940054a1f9d26254c74a441598ee051463c42f985f216d420a4a019402287c54f4ab99cd2246c7334ab79e6e0f0a55ac4951567050c0c548f9954214dc2b840f1837e23e2076c0f101da0d3a4d7ca9d111626ba044c0890ee60b22558ca63129a28aa25ec4bd0962277a557c26515530d643eb4a8f951e266a4f1c9e3153112ee16385a10d8a12ea553c033005d2a965508a650a011a26532853b06a51a1e343868915592a8e54f87e50c0e17a254bc08f0c0e1372024c031009200ba54ac4b1091929764a68a6313fa1b0452e899a94a7279c5294a9390ae21642da89ef0315155630b855495231ff44cf45c593de214a173c9eb05cd0a4654e8a050b8a1f3204bc8530522214203dc09700f52a3e1468992951b0c4403588c69517027c16449cf9c1a388c71a89ce951311d416887e110b12a1e49e878e950b298c4b34a139426216252ec27f0ebd172e52e85ca95073b1445389bd15033b5c76c84a91d6e3afa53fc08d148529f675f8ed294f71b243af4a799a4e1dd469443059c3a38c472342f18c2e1d5a0d4c2f103520c1253bc2dd08e929d66e68de281132a7c044835d09b929ce66b81c719b10dbe71e836f1c7d26fe16488d9006e256a385c9bf153909f654c86bf133609f43854a719d563afa529c9ef145d07ae54c83770d8e07aa522c53b0a6e140235eccff1a0d09ee54c86bd0ebe09ec3854a4382860802520c5190a1128fe4ac8a24946b349c3bc8d288bbf38f42ef8e3e945f050c20f42718eba09c43ab45cb9406172a513c9ed13ad16662cc82610bd128963ec87d0944712f454c47bb953a1eec5a78432944316ec3dd4a1f9b1609546c64a1584960b12500cd8b0fca36324ddc453137507ae0f5870a939f21fc45e88811cbe225420889ce8ec71d8c5004a13964e215a4b3c76512cd28463f182ee94171a8c1634a018ed22ab24f4ce351c9501ee03d87988fe32a7423a82d10fe21f124f1c9ff06ed273e44f8e9f137a272675789c59d863b5a4dfc7fd13fa1f121a4c349059126f6418882f0a8e20cc1eb8577081526ee2288aaa93731d9c16849b79a0e346a4d7ca9d0b7a281421949ab93da26464298b4910a9263e2fe8346931b11d416887e105dd260e3b386150eb925d62fc834692e709fc139875e8413279c3f18851041221624b8c5b10d0a19aa4b7c51d077525ae54f87e3149617a24b4c5b313e621423d5c9130b66181c3d5866491331b244c948979132225c55640bf817a02fc16249678d821d7a4b2ca030f0125864fb895f93ca277a150c2a11559256e0c68ae503251dce54f825106b20cca3b6c4750ee61db24a5c1e503c2231a4a4ca9914120dda4a3c5af060124e61148794926f1bac37382c68dc70efc05c83928dbf1b8c36f82c687d70fac1f482c4926b04dc0a687b8926704dc0b687b8925f1bb450289d491ab1dc446a45898dbe1622496c6030d0619a22b2c6c10ac9249e16884750fe61f1248bc7db0fa12446372879a8ec3184c3b381cd8ec22cdc3ae41c98392073425c490b934a269c16849078386240e01c87d492031b944f489e087e30fbc1f848ff953e23bc46c808909b923f60a184a504a615bc5888416848f091c12048fb84da09022b8c571154123e609f819091eb2a8428c81e1077523c6125824091df06fc0e184b891d705cc13543fb87fa0fec16248df894a050c46ec18915da))) (q (q (ReplayFast.packedGroup 6 0x12e414782c898670d7404c87e698632a6c3d1877c851f18241474c2f95361c943be4c2d877234c46a24c2997523aaa613c5db184130961828ba898470f9c1e44c2189722abc1a780990591307e09c8418983b0cac03183328aff2c542bf841514020be436d8e5c87732c541dc4409962a102236ccb150db10f4658a83d090d72c54435431b962a0c6a409cb1510250ea658a83a89623149c0a184171622106260dca6317a13066162813918312cb659682c898330fac30484e2982709741204c11929a27f44ef4c0f9d6e2d647618a83114e3aac4de8ea30bc23b5a606c0c300a200ba289c5130ad92e3e58a8d0d054a347c18d812d171d01761a9805d069514ee29b853b0f05302e48985b30cc91e3e5508a3d115e1e3a03cc1e5013601e2604c14108ae107a55bce1d1c6e21fc440889f1062151c55b8577106620bc76b8ec30f4a2ef472588bd0d7b1c3c714412d9a6a2e2438886bc825704b4095841e980f149c100495d93de25744a98418913737bc44d8df0980b14542b64b6193262d844ca4c03885a3ada600ced31daa178475188a897ff3b2c76689b517e92ff600282d08407081c1018229011e19925fdc093084117b66f785ed1be12ac636286a28e3f1c7c55849dd97e611bc4ee4bf9929a27525fbc52b0a2e1e0a3fac68f0fe91a4e34a85b10cc51a3634686930b091da652b87690eb52c566a982291aa102ee58a80bb15e6333205dc0bb19c92bce66b8cd9198a2bcc6614bf59d962bbc7664bf393fa2a725f8c643128d282e4628a0a97df14ac51c832e97db094420b4beb8a5613843c14be995362f9e3768b9297cb00f41128192970702c4195425f84be0902185cb83061519263238649058d2f8e0e281c115552f864a1854314552f7e2fd834697bb0f3c1c84b3b93be2cec4ea4bdb9962201c6708ce314e6330c3f54a6994d21e025ecca6f0a6e264a2ecca9905ee1762488c7b50c7e24425ebc3070f6a18fc3cd4bd597522f4e7238e490e1e38a440b4bd18d8e27fc4c949698fb625a20e7c6030d0619aa0e5c1cb039e12e25e7c52b0ae92d1e69382151a510cc654f8331159e0cca44ec7b504d5219e550851907750a964338d131a3d096633382590cc90a8615282a08aeb2a841ea8b470ae922561758790861f0efc057830e8827104c44e43dd882622521dcc3b907b90e961d28ce4962b02ec673489d962a22725accb151d611bf62bf8e431cb910262078a0105f2105437e4407880e28042048dd69637101c6e94a23880e37422bfc57f163510467308410941f2a745078a22924f249c54e4afd82d2256459348d7953e149c46b4a25903a2892526c17715f928fe053831706a523264128a3e918722dc46145fd8e4617f4464493582da24d21f4c3e904da23c225dc52b14990a6e0b484ba816f014405b424785360fe41234aef88d22d62491caef1531172e49185ca979b0fa41368678868b023c1a2438b84aa0e2a403c837100d2f2e5308574812f27b404b44a18fc6279c428449d894212745554bc9947a14025e3ca650a012f162d88856978717c41204bc1828607fa543caa1115e29845434bbf85aa0b1a5dece5f08212eee2e38a9c9773254c4a683ba976f127c2288420954b2a945504bb593da16cc4284bb391e20b12552c8af147a1c7c5524b7d915e2df2357c6af0d452ec64a68aa0975f2a3c168479394921e4a5bec309147a1c7c5be4ac589760b1a2d5c3f307ea0b12180c5ab060112ee0b281610e3612ea553c101158a040a440c881112902de05b816f154d2eb61f0860d0b3629cc6614bab9c8e2ea658d8e5b0afd2c8e3348b230cd52e9e396872b058d2e9662a811718a52e6e02f8b9a97472a6c1148ba185d22d143c84b9f8e0a2a725cec88d15392126424840e973701941014b9995361ebc3cf8794972f1bd44a889d4972b207c4f789de88db2a743fe846c97272a6c1358b330e2d25d638e861b12e90cee4fe833a9047208c54e4061840201841034b919a261c4468d8d30971f21b46a4887507a2160420388791ba222046f388951bfa227c70788311c42151c71a8ab71c9615dc72f8833082227264178b1513912e3676b882e8d9b1b3454c4b8b806e070c0ca477b8a3a1422384cd271a521c243bd8aac8da3149c12886d0971334dc6898d1a970f29e451a82d083b73b2c76686590b25075e0eb81db15552e1604d8798970702d405b82c496b3119c16489b316b127c67258ed71cbe3b0c20887a5962a3aba071c7a513e21e4a06ec0e301ba080257ccaf9065d2e0654f825115952dfe3978b7d94ca28aa5bdc31d0fad2b2e54f833315960cb25bcc25105911b7e54d86df0b6d2dce0b1815f16e62a6a5bbc7b50ead2dd63d186070cc92dce3d086df0f212dc63928a3d14552dbe3978a6314552db6001836905912dae04e86ac96b3000c16847d18ff61f425aac04b15dd2d4e54c804b045a06ea0dcca99036e2b140dc4b51826e2d361128200969727b44f04b4980a600b40c7453f81fe015c07d41d983b20a2429f4b41953a1c146fc4b3f94c61dfa0eec91b0721075666b8cd903aa077416446278d06189a59ec18b01220632086c10d021e2aaa123c26d048d2ce607482c88af72a8428b857a966b115412784169663019402f81fe965f14741954b2d85be0b42568cad116162b62595c90f12322ab2593c2551576) (ReplayFast.packedGroup 6 0x2a6c5f3c7b317cd344600286b499f71e947868cfa9a1f0ee46848d4518f7344c5c88d1b18f534167148e2319f9340e70e8eab1c622eaa680cd45077101f603e879896730d4c02e8b3899fb38d443f88bd11022ef444f87a519f73b0c67cced7105e2b2267bc1211555013e0e1804f0fa92a0e3d18a8299eb24ec42f4c05844e3012679c519028612942d5841899e314bc02e46d58daa1b625d7c621189d09f613e8bae99df254c49d8ced894a31fa675c0c1013603ea674c89f0f4a27164e2871499cf27bc63f4ce587ea16ac56f8c8099bf119c23482c899bb24ec31d4cdb82862fcc4a98ac1172a0b643968bdf0b56027402880fb0462067449c819099ab29bc18e834a98c711d46314cd38b62214a668c93b13fa217a5a7caa10b56219a3e7ca9d089e1fc41688475169e1f7c3e745998fc628e42cc49019286240258ace1f1c622f4c58a8e468447088c0c642e585ca2f8a357c6c50d5d333e04c8aa692f725344bd4b4b929e28924bdc6e516951aee3f189e712f51a9e35386bb0d451c7e36089b51329186651e871e81a30344066818c8bfb18642fe4ccb874e2aaa5b8c94d14c22dc24bdc6b112f52056408881499931f643e84b198b8e2c62663c3090c5d330654d86e50e4a1e42455c6d70aee22ac394436394c6300208ac13b0f7102ce04c811506c602ca44bcdef112e37c2371c3a30dc52d2e40f8b4a92231cbc48846338fc618ca65fc72d196d32a659b8ca8997b08143344cbb8d6a1b6420a880b101d32e63fe8bd0996f186c5ef4cb584520bf22f5c44f0c0617aa460c7dd118132ce3708ac892d7181c4b54caf86de0b241b4ce3d06d238fa656c9e7103e2782494c1e119311e0649487809957244c23a8a10995305fc0c38ca2994f0b7446c4b6d9c7a38fc1b78b6d0bbd32960be8183194515562fd8554851b0a3459445b99a4e319c69443018b720c1c18082c69947242c4ce858d0fe61b041684c99826e1ee2647ca6d067531ae360858c92df25bc5504c63932216c434f4ab782862ada591cb230cd616d40c547fb915e1fec46440478062011a409c813102930560f18662981f26b44d88aac9803323c163424184822a6a5d6c6a705a12ca654e843316521f122e0c5c1128d2e3e4d982d085f3212417c8b1586be384a448c7670eca1d8c44882d0959b3adc75f8c00906720cc2bb4ab98a1614445554ab78a5628e420c4a838c0e1eac649818a8483090464c88b3116a0c1c0a1846f08f22fcc5418519129a1dda541c4191286279c4f0881f1539287e1148790940331ac55b46db9c0a31ac5c7457f98d6303a20acc63182a2eb2207ce0518c630542bf44099c0a3054631840885f3381460a8c63162a103c50082f9082a1b6c72b49cf98d62a0a4decc6b15991c9e7028c6b139d1c5663589bc8e0f318c60a8e05162a1c1a36bce05182a318c58a86d68d8738146318c15162a1c5420a8a1f1572280417c87270d852c867028c63182a2c5459048159c0a2052190cc63182a2c5419046d3982a318c36948779c0a21da2c0ce050b010f2e60a83ca87b7381460a8c63162a0f6a409cc1518c6204a310cc1518c6188235bcc1518c61ada206ce0518c6305458a840c900b305440246d5982a318c36a4b1d982a318c58e460d982a318c30643e1982a0f820d4cc150351166e631859a90cb318c432400b98c6002c67d8d10903738146318c15162a206a2a3cc6b0a8d15de6358576994338147064c9f98c633e264ecc6319ed326e7028e0e993309040a18c990e5e090264cc47908de253464c852b0a320f5264cc41914722dba64bc221038206422bec6ed13ce250c40f857c992b0c1c4f04c93922616d4332496b922625aa648c1430a32108a647c5a10d8a264a58cca9d124a17043e6424188f211bc23e847b17e6090247acaa10a1614bc28342419542050c28c8c7f076a23d4211893b0a6e29bc58c899d063a09041df8771070d3236536893b19171ff44ce4047808e00ba644c66505d60e1a643c38915b72b6c1c849b98eca26e2642c1390f712f465368bd099070bac3ca4c81806a303263fc1430a32106263ec3bf070d0ea66318e05182a37641d44ac998d620d45644c7b9a6633fc4054c7984222aaa406c80d077131de4a6877698eb27bc4eb4c73827212940c540e993ce250c4eb405381d20284164402b8056014c2c84c719286217a637c09f0126064a603c143180d31b629b872f154131ae78f8a6f1e41218e6318cf910c52e266908b8898d308c43ca41cb954225343c141c98392072c075466d8cd22c943364c67843208541644c6590460bac1df83868de71bcc0b98a9898c733b43988cee98c32a8428b83ba8e631cc454d468b9542156c2bd45058d16219a27fcaa10a0a13fa574c42115d2107262fc11d01f930d64898c3498bb0e4448a8c3498b7391c6144c598f4a3b0a62bc4b906593146376873a989f203c36c4c4d902e2122625c7f308650cd625c833498930fb428c8a2e96170e3c585838c988f04fc0c74bbb97761eea60bc91b07210f661ec8c15982a0bac60b4c459446379a621ca9f1226181c3194a2f892a28ba620c39f187b02e41c64c3b904a209c1634c3987da156c52045059626141261bc3ed10cd1a2e3988a9a87b30f640d4868b187d30d62d788568d471bd43514b2d86d224145964b798592094425f428f96f2)) (q (ReplayFast.packedGroup 6 0x20223c9c7ad0f25044608881049a7f2ef469f4d81905e15da563c6c7158d35fe0c88abf031d0bee17d8c9c97b72f6c64e4ca19bf632826bec63f0f6a34126bdc2310e2d35e62208aa69aef1ecc5c94d73937635ca1d4ca99198a29cc1d44d7587360e3a3f2c9eb0f5a1f9269bc2650fad33866708d369ae72ae4210472998aa0474629457785c620a42a3872907be15dc1e1442188422b9420d47b18f621e5269bcc9d1a6d14462518511074e08ac2b642d7807612941d18adf05ad35c63d18b0f0f212276324889c935f042c0e1807092ff1b1c7658ecd12fa25fc4d9875b135e26e23efc7df110a215a6b7cc5319ef047c67b475193721d443a78a8e9adb16843994d6b903e2a726b4ca6f14c613fa6aec7051a451a1e343866c901f203c36c4d599d963b342c2846908ce1aaa67cc9df12c227ac3b1428d8fe60a344ce49a5934a1fcc4ce4b01833605fc0c38b00997b119c2104c3d9d8626f44538eab1d46178467c4bcf977a1e944de4b53877e30f2111c1c104452d065ac8ec296730bac1df864a867f016419f480f9a72203a589ca011c3a22f47658ecd1c622ef423489b50f4a2db462d89bc8d5f1c6c3574aef883a2c4c20b4863997a199242fc52f0991114e4da8aee885732c454c8cc514e63572214cca1168110966f185fe806300c43ea43658d6627644f7860e825f04bc1b2842b028610945f98a9d103e2534214442597e6254c1f38425172a2a72100c4fb09ce0802215cbf31286217c40f8a9c885335645e74365825e2a841f38d6515422fcc1b286f3028614646a6881f15390d965508155025e0f9c29b8f0d19622c7c05d8edf028614642a887d31a7a344c1b28cd115390d96751860f176e106c252842908aa114c6e28d1715320bec64e8a9d0e0a35a46ec8453085610a460184a902aa38a464f8863077e1f5c59c8b53155603ac1b28e131c7e394c36d4d6991b22f8c1d9805c9aa70efc6a94d67863621b4691436d9c7a38fc1b2836d1555347654e8dd90e0a34726b2caa10a6e0ed26b1c0eb06a50a3614a828c9abf0b7c1644bcf979e350217bc2f70e652ce6214842708ae2ce26acc85f19ce277a6abc77118f935266a483d09207075c4818cae9a8b300c21d8ae89a0b1c643d18794980b15441d08c0497bf2e9c3da8b9296c70f9c3048c9096970efc1c7487399c23272359c9d916c627522bac3b306a510964a984250aea14ac20b46478a1e1422307c3e718fd140e28e85028bff37e4650412f825e2a844a6877715350d6e5378ecd0b0a26043098756825f2a6c54e8cd10a32050c7518b4b0e0a207c5ef82251d6e38a46588b1f0176327c4318bf31dbe35346ac86f30dee0c1c54c8cc505f60b645398af7193a357c6e28d0d054a21ac436835b12a6253420d8f0d0e5a355c3f5859b1a3204bc1da8d4b1a7a29bc1e88d4514460ee44398dcd0d6637a464d88771bb2378c72987271d9a2604234846705e226fc04c810901720efc553412f97e62a6c54e881f19a2050c28c8d5905f632745a58bdf044a353418382d906b62a645398cc519621cb46ab87eb0b3634644a68f0d12a6106c57b8dc50dee357c58f80bb10c6327c68682a510d621b43798ea30e0a3adc76f8d3d1a920f4451188731ca635141dc8dcd0d66326c43b83bf025e0e146ec8de31bf232846828ecd12fa2604234846705e23582097cbdf15362a746688bf3103e050c28c8d5915322d2c6a68307044a0b641ad895318fe048c20d86f3025e02e4070838e825f15440aa872d0a32050c112895b01720e3c63783990c8e185c5f1898f0bfe04bc0ff435b903e35343798d41172a0d6c2d545f38c1e17ca6b0c9bf0882333a637c95b18de06840ce80ff021a11842204d5f963e02ec64f8d0d17122e9c6848d571abb1fac2cd474b811a1d2a6adc1e103ca0b126acc6ed1a8e31426abc1a90aaa30fa678c8d919e22f8a6aac03d007621420ebce3d1c7e32bc1b6836503ad354e04d834a9aa3207c18389d898c7244c6314cd1903e33426a7ccdf1d99350e1df87710c9534be3978b929a5b2ef47238d3a99df1dc45c24cdb8b3634225efca9b17be2a844a6877684eb02bc1a5831d04e931ee46c81ba97bf2fcc0a18519153a207c6a68bf3153a207c67a8ea315362e5c5a58b0f19622c7c05d8863193e30ac1ec8bdb193a34341528d3d0636344c68f812d1a920f442038d2f14e634b466287eb0b36342463d8d4507722c6c38288731ca614640a189131d6e3b7c37986f7060e2e9c2aa8bdf0c1e37646f38dfd193621dc66d8d41083225346778f0d1b8a37346f18df9194234142c285b11a8535363998d4792ba27626a1c88b0b89336e1df8b0f07e60fd43b88cda9a83217c4ef89ef083134fe2098d3b975215fa69cc59b101534be6978a9a9a6f341c69145a98f661bb45c9872b0e5a16842d44d2f97e60a1454c8d2d8f661bb439d8b9312a624ec4a8872d18fe30ec5fcc9ef13b12cb671e8e3f06de2cb2142ca990f661bb4550828517f131de63b8aa09a571b044da858c98371ca42bb4b2d92122cb22eccdf9194238722a0c57314550a16550894d1532306c1428a630d8e1504317427d83d609f22a0c5410e6a06f42ec4d258b7200145c34d239c52347c0968d4907a2288c68d8d3110e6379c6a28dfd0772326c6e688771a3b378c3934d199a1231ea68bc7311a2b) (ReplayFast.packedGroup 6 0x31fc03c85ab02de37ea33dc7190f6a1d8454e8ddb0cf6248433f892b0aca11d459481cd19f226144c487568cf71d847048dd1013a19ec4b38cd509b138362d0898513120bc2705c7af0ebd368645a88b3060e36825dfc9530e3218f43608967136a35a44cc81e5050e2efc2d54e098aca3742703c61d0eb938165f187d499c332c458f80bb0016342c1528d1f1a6a21b45398c3f035234f44038ce09bb72a7447487fd1bb5380e54d8aa1141e2d746e04dfb828608940c580e116a537ce2d886669b832a843978a6303952c6658c8d3e9b43286c4ea4d3f915a22c453687fd1801310e00d8d3e96b72d6c6214d3f803200744df4ce79bfa21da1edcc4f0e221b6217cc3db05f1273e6e28a6b06ca338c58a8e35175221fc45e8eab11022ef43d289ce941f09043fd4a0d95420f9c29b84c890d71b643108711189d130e42689de86ef1f8c63f4289953a37143828dcd1bfa21dc68e42859c5237141428a6b1b4221f2142cdc514d60d946718b151c6a22f469f41bd953237cc0de8a0d141e130c23d8a9b0f661bb4142837705121acc4ea89d912a6339a144c28910d5351e6a389d48c6f356467e44c39be6283c3988a99037a2834363824115361cbc14284c3153228346f98a0f0476090454d872b0dda24ec31b44c389fe050c28c8a6f02b204941dd88bf09860fcc5d384cd05aa0acc2d580c1077e0e1c32582b09abb376454e8d131b8a3572507ca9917ce2a6a4cdcdc11539224654c86c703d60bde3ab82f70ebd0d9654e8dd90e0a205217bc257133506f66f98a99141e2a6c3d98dfb05ee2244376855b06ca0a245d381bd13c5224654c8be71535223e44788908dc70a7437142f785ee37ec29b843b076938065878d4486730e641db838c85ef37cc6fd8a9915361ecc5078a1d116a22cc50d893705ee09ac175847d067137ee5508a9915361cbc3d98be89bf3244c2d785489bef2c546144df599d60b126f9c2410ff537b640f8c628c6f30ec31b4deb877e2b426f2c07d05892ace1128ab29bc30efc05c8b0a951f2c3c618499b93362a3c4b982d0884712540a185270845377e5c380030b710f7e1ef83c29bbb02640814ddb8e322a7430e87b516521a743ae4dc188ea37026ebca9d11161eec0ef8856816b221c05a459994c616646514d6f9ade31526eac5c317e1374e1568cef118d374654e8475124e16ec24b44119c8e10426e5cb1508212a0e0f981f1150537265c38d229b8f29e435a4dc39636379a6e0c5bd086536fe5c285f09b6f36dc54c4dbd82ea32626ddcc6703fd1f2e30187ca9b7329bc5ec831d0eae02741a84db7926e0b1c2e187b306ed1f763ee87d099531c644dc874899170ed453786c716c1102e5308c8a87af0f5c2054b0199522c0235fc6bf13290bf654d87190f660bf22f4c5fb0bd1296652c875c9b6b37346d9cb911a0136c648985af16e923064a288c09b5f06a43f54dad9bce36ae6fe8c9e9b530e6c6434da788f61fea6d2cead1d7e3b6441782e307be0f0c60d882909523b4a6d1cdc514d536866718e3497ab20645ea4d9b9ab23b5a6a5ca6d0ffa2d8267ecce319f923263fb88c8997f38dc7254c798f76077c4c84a6b8dba17fc65087051bb620422bbced30aed1b6667f8d130db1259638c8be6922329ac4b2486b837a2e9a31cc641197d086e6938d29043631e2227c2d1089e18e2180c64302be0c02185c013002a0c2a353c7a7122118f64a887210d4d1706410863d0b81101e435840686370c6c203486d90d621b264dc31b10d90f7e2a383de87af151c1eb4877993621da671cc9b1c45327e64d8e20874b0e9464f40bb8176327a1e8cd4b07a132766718c9c8db7002c36d474b873e1d2a146c28d1539227644e8a9a97bf2f7c54d4d7d8dee366a682cd051535140e2818aa09a8b341454d4cb7916232da634c725153525ee4fe897a8b33166454f48c1915a230257ec16715f91b46010801d0da12c9e0b38169164d30161f28171092a2a52158c823056125066be8a9a8a23154428846af92821aba4b5cd451d6d129e2538c04921b25ac54f47f585d631a205ac90d0fe901e605a807893bb27bc4ee4a4d949a2a62464c8b31191162639589410d8a162258acb150609014e03480529b3f00dc08581c3009601c2696c87b110234b26ceccdf15dd360e2d08d829b372a642e187b313c50496091812515dd36660e18d589a5b387471b8e4b103234b26cbc307187627625bbc6c516ed1fee54d812f0ff6190432185a11b062fcc37a87329a9b1e1c6a64c0f981e3b325bbc61d16ed228e45187c6990314641dd47fb953604bc5f987fb1902209c6cb8cbf0b41365e4128733197e0c1a640c1430a32353437b8c81197e1682640c1430a32353437b8b97197e360a3fdcaa10c5625343fd8739060e1cca14fc29f19012ebe35a8bae9b2b1b1464748cb82da232a4c7c61b131d364e060807d812a01f258ec16f02da0b1236ccb1d0db132060b78c809a9f353c7654d919a7a3402563ca6d0f662b1a6c7c7b30e321e6a6c6c61b0b41362e698880c8da73b2c2f1cecd13623b342c2868d135a178a1dcc6d30771213e42b8b57109d362640f87ba8e371b1438d875a9b0f14642d583ba96332a743fe8b18948714645214d858a7e337a4e2c89f1389360e61d8cc9058d1e4e48989eb0f2520262d58c7e8f9723cc3e547ad8b36)))) (q (q (q (ReplayFast.packedGroup 6 0x38d4766887f117a22045de89b3136a25f44c080bd0d6a318c178875b187e1d9c36c403197e604bc23d8cf5037a29cc658803d18560f6440388731a262c7c05d8d0d1a3e04b400582a5153a1c145f98a9b041a0674097847b1b423c3476f8dd902aa3a8c63f860f12d614640a1895309d6351c0928c511ca62e5c0b986f7098a10ac21f84cd1a3234f413c83d11a02101c58d88751bce37f443b8e2907e637641df8275013602642d58ce51b8a37346f185ff19fa00c46a7407b92a62752018c1c3006100f65f9812f08f633d40de8bf3153604bc0aa819d041a11ec03d813313de2a745ca8953024636847868ea319da2b9428c84211bb22a743828a7319622c7c5f989d90dda331466688731a2602ec6868d1f025a002c1528d3d1a92101c43a8dc51446379c6fe8877180608940b98c4304d21bdc21f8e2905160c1c11a8e53174e3b7c09e8dd9153a1c145398cb1163e2fcc4ec86ed198a33344398d130176343468f812d00160a9469e8d49080e21d46e28a231bce37f443b8c0302e6310c76f828908560efc05c8d190cf634046378dcd007a378c4c885ff111618da09eccff1a0e346c09e8cfd0bfe378c6e68d011a6229e451a8dec827b3b346a7897d1302119c0438dbb0eb502f675184a50f4a37144de83651bed01ee1128a9d0e0a2fcc54d820d033a04bc23d8da11e1a3b7c6ec81bd14e6344c6588b1f01762bdc28c81431b8a351c0b986ed0dea1bdc09e8c430316331421f8033199a38a47298873195e1d2c69e8e1300f62fcc67a407b9d4631fc4b584f70b561b6c05e807b1a9d0a260d48941187d0a16287885e8473267459b8998841b06745508b5d1b822a6a0cecda7025f2a6c0ce812f041a283c45888ad060e209c2d089dc843729b45bb420d825e09040ce89ef17e62a6c4ef87fb129e22c418389d8835706ac15d82d315b506ae15d82d3071105665118dac825f2a7440f8e03048204bc0ce89ef17e62a6c6d089df12a6056429b83b482b309040978bf3033a27bc54d89df0516254c7018da11e1a376454e81231dbe06f45398d1319622c7c05d800b1d6e24ec4a88ea3094a128c47a8dc50e0a394c0d58bf313be0a2c7298dc512a6368449d88f51d463adc7868a9d1dbe29cc6898cb1163e02ec0058225076a219c282815914de34f410682251ca62a743828dc512763a8c6ec8d13046a02e419c810d04362f8c555822d047207b41088cff039a1d6c3da89811d9a3382106c3070b4202e419c810d04362f8c5558869045a08e464d820f03da084467f86cf1a16331466688731a0e35746a7804b0b8204120d5cc2b161e244c1ec880710e6343468f82a5025a21b41da85190a0a056469e84211aa2057c11a820d077e35bc0d587b50cf625c47068b2906b633fc4428d071b9106ae6ec8a9d0e0a37146588b1f0176002c53983d9100e21cc68682a51a26347c096886d10ea34f46a48a231bce37f443b893b1d463adc61f84151a3206ac6808cff1b9a0a24388828512fe313c6628620840b379c144419d8482067449d8bf3040a2a72143c6b90d52282a11dc17d0d6232a2102c9e7103e277a0d2c93b160106767018c7f07ea0fcc0ce88231aad06767298a9d17e62a6c7018241141e36847868761037a376c0ce81bd14e632c43b08c2b07b2201c4398d13163e02ec6868d1f025a002c1528ddb1b8a21b44898e53153a2fcc54d8e030482283c6d08f0d1d463b7c3888db11bf6183c63f81431a7e254c57789df13d634f40d28a9d0e0a37645398cb118560f6440388731a262c7c05d8d0d1a3e04b400582a51b8a21b443a8bf31b6234fc69e8d491446379c6fe8877077e19ec61f89531b423c3476f89d5046e38a43888cb107b2201c4398d13163e02ec6868d1f025a002c1528dc510da3a8c376878d198a10ac5df8d191a1234046ae8dcd1d9a273c4d98bae834b1d345ba8d45040a1ecc3db842b1a12178c6ae419d99fe183c63f896b0a32050c4a983f507e6049457781a50e6208ec3958d4d09fe056453784c50bee1334159819d1a7a2c645398cb118560f6440388731a0e344c58f80bb1a1a347c096800b054a37144368913153a1c147518edf1c1224b45fa8cb4833b2fcc3b883bf1aae0ac416a816f004a01445d387d5050e070c0ce8d851339069654e8bf31b423c3461581a5115a22c46ca8ac0834b2fcc4ef89e513d6050c54e87051bb229cc65883d9100e21cc6898b1f0176343468f812d00160a946e2886d10ea3a8c76f8e291c1206942158d1910160f445118de71bfa21dc0d5880d14f228d46e8892b12421c22406cdc5101a37344e78d3d189d32d65c385851ab92fd62d886850ccd06ae43b8dd91b8a29cc65883d9100e21cc6898b1f0176343468f812d07a2288c6f38ea3187e34f46808cbb051229e451a8ae317e906960d581a50f661bb465a81909c13344c5398cb107b2201c4398dd9163e02ec6868d1f025a002c1528dc510da21d454e8ea31dbe18fc61f8d3d1a92288c6f38dfd10ee32ec53c8a3515c62fd41448d011a3224bc2154cbb9c52344c6838d1b19622c7c05d8d0d1a3e04b400582a51b8a21b46988d5d1a023b346e689b5136632ec4e742899c520a226fdceb718060f9c5744ddb9c0633b41fa83f31a8536c63218db099f301841644cd5823a0b224c4c63f1a891d86120876119a22a723b0ce03037a) (ReplayFast.packedGroup 6 0x156c3c184b917dd090e4a182871dbe263454c817115361cbc45c88b7060e2e4c118848909621b2c0c287af0f6e22bc54f8b5f13ce0b9c656881f13ee090c1cd829d1b5215642a9855b0f0614ac5168bef0656147c55689cb04aa0b3c1708c8110b60de42d98e0484873b7c45b88b909122a6c183898d0e5e2e4c118881f159e250c65689e7050e2a640b884b10d961ebc3db88af153e2d7c2b1824304be0b7464083f905de0d641df809b04ca14dc1aa45638c86251c2d78562850f125476f4243917222dc1438522830b2a6c39788b9116e0c1c5c982311dbe12244c68a99096222bc54f8b5f02e21b2c5198c810b1611dc23982430cba2b3c0428184959f0b6c52682c7161e01644a34185953205c41628ae500a206142c84a3381162a7a2c5c0851dbe2a64258817115361cbc1838b9304621b2c640858b0612250c16a8b828b173b7c54c84b102e22a6c3978307172608c43658c810f5e1edc5678adb07f20b6c52682c7161e016454e882d128d0fe64f38edf118e05c4519891b07360b9c1fc839b12363b7c463855b09021e0c1218a2d15ca16d42c58a9c87f32a541fb83f90f062b9451685b51a7d28ce76f88c702e2321c2ad84810f06090c5198a2d058a2b9401a85b5153a2fc42c54d3f8b162a725f8ccad13ee2caa5e8c8af153e02e476f839f077e2c2a5c1cc1907ca0ab41214b2587ca26ec271456d8aa615b24e5ca9f1dbe1b444a18cfd17060cba4c6ca9b0e5e22e445b8bc090ab2a7c1cf80830655097e23a881f19a62632121c24304bd1a8659288548b27209c1838bf0899b1e0c350852b16f112264a68bd1153222e445b8edf139634fc54d83070e5e164c23d848917262fc402c84cd191e2a722c9c8b7153634fc45c8307139622bc54f8b5f15361cbc0b0894d17a22a6476f8b9317e219ec02c817119fa2a744fe833b195a26744f084cd13de11f423c84b30956050c64b8c87145e0e741ca85929a7f25342918d9515392d96125841a93973b7c41389cb06c526264c48a9a95db08940a18ab315da0622031c06313b1238626681b395da06ca3f0c2eb071d1f1e045835d065d0bbe5508a9b05ce250c3978a6516ca1e0c45b88b911c223945168307172632b43d787b713ee2ab42c5851f0b5e16c417787c70a461f84347828705a12d96550863716ca2b725e1cbc305890bfe4fe82fe944f1b945134d219c6e21fc440889f10620f7c419882f1a3b3b5c76187a5177a34661af8e4a99fb14ac28e878299c308c454d872f1725333e11780ea997721ac6e38c4e996b0c743fe834c88931cdc22444bf8592093c25f4bc99792340264ac31d11e101d654c82c911b201d40dc4c8195322364164814b03712ff60b88bfc821304246ee4b6795361e743d7879493af00b401f460b8286182a033ceb71d5a3afc5668ed91b01018e5b389d680ab018c02a834e80af019c02b834e95f32a7c57c832c86b720dc54c8cc5199a0d6a637cd071a4204b2623c01f0032026425c834e981f08a4398879098070bac1c34bfd892a03c2290c9ef13da064213cc52104f12fee04c87e700ce03f25e4c3d9106e33344398d18978f026c0574bc1926e35da5dfced7159320bc5644baf8ab618ba5bbc30717412da6550851907ce0eea102cdd9163608125a6c3bf118e0e0404d8aa68b37166c64382ad0ee12d164458bc4967f04246674b37981e3b2a58cc0cf01a6062a580ce291a390206040880c95cb0b144638c0c95b70f943048a2e8edf1dbc3b646119b8a0d921a3c611068d28963fc8916941f02143cc4a0b8286089c0c4467d813a19f407d49dd8f46149c04589cf84522f024bfc229028601824b5caa10e5e2cfa048c06f012206e249ac2290286062a45dc72f0efd21c654e881f13fa21c244dc34f079e1f32449c4b911de311a173c7a914660b9a438ca9d0ffa24943e64867903e27bc24a8c10823318244dd804b045a046407f459b877e2c2a1dcc3d9106e333443987eb0b36346467f8d130771217e0a08457083520360a18b4c8ff7246c643443f887e360a3f6c07700de2bba3eecbfb0831162e40f858a899b08c42664785810e22ea2a1c54307a91d8604c80fc8eb3160443c474b845e099a37fc5b9189d1b6e49f87dc8d63356c64040df81be1ac235ccaa10e4a28f40ce46b181ae07fa354c9130b66152233dc7a70bc518de550872f178d178e58787908a1f2a843928bc8898b35ec07d4279898a07fa0bcc17904f1027e03b809f0371133636486ff0621131610b821305910e260f0893486b729cc43942d38f5e1c5a15dc759168a1d6a159c53515550ac623f87d0851705dc0f0814d022909e60bb82c484d3250c5bf4235903e08364f3893b192906f64aa8a24833b14045b483d4827b0e8c56f87ec82672a8449e8776825f376454e887510e237bc6f8889b1bce224c5118b87024b34c41e841238eea2ff463340318062207c54e40bd860e35b201ececd12fa26043ad87570f0a19b433282630b621612018cbf3025e11ec67a8dd9153a1c140de8a73196200f461583d9100e21cc6898b1f0176343468f812d00160a945f98a9b025e083423d803113de2764376842b1a320f442038875033a2e5414583071a7a340458d8de71bfa21dc13486f7087e38a47298235174e33144a98da11e1a3b7c7518ced0a3237142108dcd1806378c2ff8ce319fa)) (q (ReplayFast.packedGroup 6 0x34c2713c1f103e6062a46dc8c70df507a66938ae303d2236a712c0ad01620d4a6afcba50e52357c35a4d91999a21ca687cd3d1a912e465c88d90880b34f46874345880a3b2a130c2610689388e0108023003a145c5eb4e21929a3142665cb0b0672332a04bc5b3012d386e54d87b50f29386668f8d349c2f1ca46924425953a37643828424887b016c034834e887310e421e83109c2333c40c64149829206ea707c6070cdd2d0e3138df6887710ec5a14e0d921608e2636cc6d0a75382629b877a9c0b29bc36482f09a5f16ec6974e038072070c0c64a3394662a826fbc7a31bed31d60fb87c4934b24f44d242718f6a187413849978d82269c49d899688e7254c2398c7494cf29b44fdc63918011ef64ea8bf28d5f1bd4357478194ce1ef44fd87808f331e645504beb94de2faa6fdc4a51bf5380637689ff13a937ee07888ef097200e44ad44c192261302593c9550ff22c9a0cec52b0a3206726fbc6010cd9317e0258c5e9be3145c23545c18dee17026f7c2530ddd124e2498241091909161228c129bbb01841434ddb8a2e337c65e84e3027e0b2265ec251197916de54d86e50b6d375654f851701113746144842a9b9304ec00b8d5b0a320182235c53708d5371e6ad83ff07691d5e3af82570ead36ee1f389bb083d1afe4da86be9647253c5914dad94da1ff44ca4da79542155c283479992861e626d2c9fd13490d262d68003069136861df8d748bc7178c54d4d87953e0e7c5754d85855a300a462c8c515412dfe2918b7e9b07260c23a4d818a6e2aba023c2af008d2316462879994760f5204ac563071901fe03f80950f31321615782ad190a231a501c5db17a118de29585170c6d1d8e4fb8a030ec535ee0258104990b05346424d77855e02da6a8c00511b10e1e17583bf070d353625584b3155516562ca85c89a7f0edc1ca8b0a9a5f222c24b4c85858a0fc46424d1d8d8a2ac439e875e99b314ac273878294432a744458a2090ff27f420547159c3a38dc43f8881113e347438a4cd7929a33264fe89d497e3058c0af8abd929a27f455e4b4388860c42519ca6114662d0c3bf4bef97522fb61af8e4697cf1cc43928a7e918320ac4604bd787ce2f46164860907f12f2e37986ed12b623bc54c4bc993fa2a725e0c5b5059e215a5d9ca6f0a6e1b142c64ba18d1a2cda3e1c1c70f852d86537853716c10dde12a837697070c24513453d940e14f25bccaa107ee156c6b24b77892a176a5b8c5f90cd914f6495853c8d431a8442c4af185d60efc58547e1877e1f8253fc22514fd0ace29782b295cb04fc0df8d7e952b2a84291862a922b05c454a485f98122bec42f43c18a320f045504091813e024420b43a5874a335c05d8b1f19622bc466c43ad953e24541d6497f8f4625fa2d4c5a915352a4e3978bd69427284c5494a8f82f22b92306c60d179128965e08a9a941f2ddc54d46b18d622a8233dc67b1535266e7008a9a8477361c550417d82fa266a0cdc19b04750ac60b382b0939f2a3c54d46bb94961aea180c1630601164e0af85928f8f1f1c54f476f85521dba4c7c1e5141d24fe3d189ce926b24fc51249198f4e24d2173c91905cd0a161428aa085170ff414546eb8dd63752458c8b1131d15362a68aa08f971f2c54f4b5f9b4a019a4b2c96515352c8e4568cc8945322bc5b843d595421e0c5af83d48dcf28a455044498dce112233ec2310cf92b3e5d08a9a82471de409141bd916606f23f2ca370fc918e645886388bfb22c42fe43c792360f1a1a4c3491c792a2e0458af894672f2c55049f58ab60a746d445a382c605a45508a610b45272e00e801903a926364218dc4849b2a7c12683590661257e47784dc923f27d44af48f78cd208a459148e7953e149c3ea87730f8e236245dc9fd195908d64fe8234850f107c14381908a831ba42a045f5828622ea1a3c5f5068d22ee252856e90b722ec55045438a862a820cec19d154121465508d5b12dd160e47b891f0b05182e293824b0c151d1e7698f0b19651b3675b8ead159a3afc76c8cb28b170e741ca8be28ac70e741ca89ba89130f3c05c8b0a87f30944210437d908211d441e825886f7337c5f682c886f30f94164860904a2108a1a4ce3f06de0d22177c72514761e0a143c04d1515097e4638bb284872a6c5f38307172608c4365406591ce01920c2cd2f1535019645b88af091222e44c68185050e090c12f82ef1dbe2a7454f881f00ca270c18485af10a20954588406595361cbc45c88b7060e2f445c9898d153222bc2448edf048605c425882310d9a1b2c1438b5f153a207c567818505de2a7c76f83e515361cbc5fb8b79103e05c41838b930f6a1ebc3db82311622050c12a824b0ee22bac1ce839506f20194107805b164a0f14080437993ba0dec1bc853f00a20b1404a879903ca04040f88783022e1d1c5188a370cc6147c2d98a9286f7050c25881ff04422c942ac83c50a72099a1bcc37b06fa3012177cedf15361cbc1838b93153205c425882310d9a1b2c48d8aea84bf2a7c1298b1084873b7c2448a9b131a1cbc45c88b7060e2e4c54c8171153a0a1c25882310d9a1b2c0c288af153e2d7c4a182431236097c48d89431dbe2a6c397830717262a640b88a9d046212c436587af0f6e208c15682af195a2b3c4fb8771058a2cac516878305de02546ad879885df272c640425f990e) (ReplayFast.packedGroup 6 0x335c3798e011532012459f8ae5044a26fa024c7f9007e25344fe8a6303320bac40f8cd71c0233443798a9917e2065c0cc800102ce05f401f82eb103e335c4a686f31c022a643c6878901fe298c27d84ef040e07f40244197832e0efc1c68c7d129a27f440f8c1113de2cec3fc821f0002335c37982c5004a31fc0fd852f0a6a162c3ea42638fba315a12bc2390ace29dc6ed421d8ff227f42b485950eb9012616283bf09ae334440f8c11129a335c3798e0115322fc43978051009200bc2da8663043a27bc1318257107611d41588c2714b9095e32f8c7e843b1d7c0e686c1013a08fc10e85c883330bac0cc423395ca110210fc5171c4632f411c421d8d2e2a9a103ca63007e253417580ff103e335c7008a9913fa2cec379816709f607f460889ef153206640de837f00020b1401288e683fb04dc3dc86c9029a2b0a0fdc25505622b5c46c87d48333026c4c7417d807e334428b894d13fa0bac40f8e01153230444f78cd70f1203fc426884b04a636841df829f0532192c27d84f9183e1f7416282d901360c2c5c28ac1011e06f431f86630de2047455340ff93fa05840b28169017900fe175855b007e2a7c63e80ff05b6231c04d898e81ff2c3c2ad82eb18fa00fc54f80ff153a05c44a587f9055e1904321847f14c606640b88a9d0ff20abc320864308fe298c04288c70be205f20cccdd31b7e05f20cbc389113224a20bec389125227f444c417990460efc12a8323056205e40cb809b02fa2e120cbc3ed118e252c08a4179855a0efc0bb81791ba6026c0bec4f5069d03fe01f8a9f15e2156c1758c7d10460efc54e86410c8611fc3978a6315322dac3d986c71412065c58787f913262f644cf83f70d5a1d5c07f817d11da242c1a7834b06320c5c21a8420832f0b6c4c788c683270d645c0415b96421c1c76a40ff953a2a6450486cf0eae15b413d827f126e1fe44cf40cd877e2b62022c46908ae2fcc11c403f8ab62ce401f40438966099a01fca9d122625ec32080cd01fe2a740de855b05d631f41df82ad12960abc585803f01fe2a742ad82eb18fa0efc0de817100f2089446d82db026e192459f85191a4900fe31f8643161e11fc16d88c7169a37946e9809b131e023c24a80f3037a2c3c3628b3302e21cbc01f81450d4500fe64b8b490086089c1d683b1008a00fc3ea81c5056630e2021c1710c4a03cc0c58c97169216d401f86630086011434b821f07620eb40ad8515040e048c10e40ff94c62a643568233153a1cbc54c86c70f661d5c0de8a091a6224dc13d895703d6095c168890b13663122066c72f14c62a740de84490ab60bac54e81bd077e2c2c63e894b104628f40b88193077e01e40b88a3d0ab60bac4a68b6f18fa2d4c46d88b3129611dc16d81371196228c6bf8649019a065c0cc80fe832718fc5998b0f05b62d346e980f303f207ec0fe873f0b6a23740c98471092212640e082b30a111cfe30387df0cc61a5c3488bad1951112654c86cf0d5a1cfc11984491a613496156855b14f211dc11a841f1a4a0a1a5e9c81917a534c654c8a091b6d3496063841899df09546ce4cc9873e3752319ca4b0c650ac60b4852305613286714830497db385454f881917d931d663a87cc84b316cc12c4c79953a222c63c4c999542156c2834ad78132015c553457995322f8c0b881b884af28243568ad714c61b1c0f5825704f615e44cf4c818a3a304e2ad83f70a1120466508dd910212f6e550851914191cd600a8734978307946ad8735849233ca2aac7350aa92efe4898b448b4f2a7c04285a68b7b0cbc196891b04aa215a2b6ca9d08ea125c50485bd124d0dd62d28e0b0a3d0dc61ba837117c514962928227073a15b2545c29d0ab61232009c015002633ba00dc1710046007c00d84b11901228e2008c9887d30ab41f442c3832227bc24a89da857f0efc05c8b3e8557208c1c742a7857e0aac15382c31656228a188caa1115e143a0d9c1b30621198624a866094f310042418d5694cf093c164486f9d862efa3ebc10b006e03923e4ca651c0d18d654f86350f92095455b470d9532330c3868d908f7f31bc6a4459f93ce1f6c2cf466187da0dda32fc2551781171625c8a8b05910ff63cf87a915590e261fe838888572a841dd895307da3322202c86f1bb2379a0f4c537184102de69a8d131a3d005e00b8c3f03522f6c2028e2f085501b640f87fd1646299a00ec639087d005e39887bf15322a6c31f87b511d62a743df82fb080a10ac1ec8c2b15361ed431f8017153201b439881e51a7a344c680898919fe341c68d8d3114f228d40f4801d000a349431385bb0fae1e54330865f016e208c56f8b4504aa11d466885c518fd02de05b8c131ab613b4340825c982702e463e47d78172156c4638c7c83d308942dc803703d11efe39887d70f7e2e4a3ebc6ed1535097612e8c1301621f5a3f5c3d90fd51a0630e89250d01066e3d186071496066a06ac0d5020938be3988d148edf1cc43ca476d8aa2155c55545a59112221c3b785a50ed9005e00780171ab538ae53c8a350cb92a266b7849f1405041e04c81068cbb11d46698a8880db38ac32e8a9905f61014215800d00da0f6461580b7153a231c411803302de254c4fe89df13de2aca32eca9b07da254c32e8e009c5b307419588d901b60632715c1e50b55349667f8d071a7a344c68d8d011a4a))) (q (q (ReplayFast.packedGroup 6 0x2dba1b3c8d91a6e0d8646c836106ce2f8a0e4ca99039206e239ac5371ab63202281caa10a6e140a38ec88f13711c366898d388e0f2aec48b46f195d61dcc02f82c88837107c57d841a8dd7346c09246e78dda09aa371cd5b0aa906a60d48873193a2bcc6d746df86d6333464e870d196236ba36dca9f0fc6292c5ad890c870321941c043ad8c76191c15282c307590f2e1b583ca8d9f37fc64f46b79bfe338a356cdff10ed1a8e6fe8ce2880b2c6c2024677963637a233aca23080919565118de887a334cc1e846539a6634021d2c3a51a1519461d28d0c80170e9400540bb8176342a323c0bb1a1918ee05d800a882b10544054633882a34221ecc3d9100d18b61ec8836835306a4403456d8ada2a622decaf90b79188e3b88de48b8b171454f461382e232121fdc6e51795005600a83fa8b93120453c459b9b8e2a820a9c153153509fe4a7827e8b2b1bb412b400994b60022103c3cd040d164e3198a9e82eb05d445142ef85de2a82071ca4701c5155661b8aa08a2b24ec45d430182c20c0212ec25d154104d60b681348893112454d42b182c60ac2153c695054d142645a85548037006c54c44f380221cd2023c0c3008d13a60078dc889c3209459144d782c6164a250c81d1269124645686da86b7208437543278e3a22c218dc6e513da018a144c55b0dc5054e3218b72825b34f466283a51a26054c144831b06b604b213bccc5074a0bec13b8d3d063635246e8832688df22e44ba4381854a0e021d7c81f125d0eb66a4831a87031efc18d412d825a35221b6ca050c750dae0d48836864f34346848b88861f0fdc48a42c39a261c4470c42778016343415242758a462b7212ec94d12d504b66868d1f0259075e22080e483a72a6c0e8c7b5131106361d28cff0016342c15241539a26002c43482a50e2233fc68540ed8a561464373404383ae07440e9836c8083010454c8a1d116a22cc5124041916622d42488595008214d429784f315362d7450d8c6d007e010c2708171153a286450e80ed060e27f440f89e113de08d401f81430832107c12a8d2b0bee2efc16882dd143e3492076c5950ab62a6c45988b5060e286c54e804113fa1244279803f103e27844f7823509c213d40b8848d141e0904114897f0286107c064c0c7050d010e0b8855b077e126c14e8a8b0722283c1208397074208a41658be30319010645784d70a2a16542ad8a9b02e20efc24888b51166010427e804309360a745458c0307220c1c1208c0f1c4a0b2c7018b3d031a032416440438082078445784d70a2a16542ad8a9b116622d4183804109fa05c454e8491143a166c07685b500860bac1c0879102a6165454d817108de24620a9c495091903b640f855b122613a427e8a9b02e20efc24a84a101da0bac3b88381181e097424681430322032414340ed8ab60efc63e8ad7118e026c1878bfd007e303a064c1a100ad010e4a58c7c808316542ad80410802146428440418b2a156c28a88af077e010c54d81710922287445a88b30b36010424d829d1a860e5c1d08c0307fe0974246830704821e4405382cb04523842020c4d70b2a156c2cd8515115e0efc0218a9b02e22a742488a1b143a22d445980ed02e20efc15682af0702231c5a68dd315ae026c07980c9064e0c3c512801b04ea09dc1d783ad093202bc13a88d904ee1f5402089d681db300c6ab83ff04ba14240a985c901320d3c076836b13fa2f8c16145c98b2a0efc2ad8c03153605c454e84911436287445a88b311b227f4161c3070f2208a40a182c28b2b2a6c54e88b3116a207c55e456d877e1b2c025816d02de37d22b4c22911b9015e04c805701f9145650e88b5116608c454d8307007e09aa26bca9b116622d4183803f143a1ed413543fb87f623ea259c9fd19e904d60a681348923287445a88b3153600fc36f44718a5e191a1edc6b707b5115e6ec8de3085111263d08cc0876327e44d6840a8647219c63f43198e361cf4558430b8c46157419f427f90561f42133c1df1829098e3048cdf10fd096e54c82310d92238212bc7b3030900265038008847b023428e81e116a1020600a800d1ab6020210fc81f1539087633b86750f9900fe01f8a9c840f08bc29a855704cd07f62a8839d071907ee03882c8832702842ee417d99422ea2024c193153d00fe0248a9f037a00fa07fcb9b0c5a2a9a01fc03f13fa253439986f5161d012601f80ff161e1fe401f8cd10a2e25344fe881f1c022a6460889ef17e20efc02483e709e608e40be884703f60ac40e181bf188e050c1bd41fb807e207c66b894d13fa2cec3798c1113de16d43ea417d85d60efc02484f9033200fc4fe87f9129a0f9c2b384f309fa06f40be881f19ae2cec3798e01153230444f7878d0f12298c0fd80031116215c12a81fd15ca33220fec00305d631f40fe808f0cc6078c21941fd8a2e2e1419685ab004a224a0fdc2eb077e066440f872f0b92061c0cb81fb013a184c30a823f154e02bc119866283f71d7410e89b914fd066648d838c832f08f412d875c80930efc0be803f19a20bac40f8cd7129a27f459d86f31c022a6460889ef0f1a1e245f8872f14c60124047863f0ca6195432881970006087404e8aa702862d220cbc1bd0a2e065c12a8262832f1fe4158885704ae14dc61340498c7e00fc4a689fd05d6207c60889ef167633443fc821f077e) (ReplayFast.packedGroup 6 0x4e40a48c73119a07e4575402f8b22070c0f44029967216da013c7a3147611bc13488b7141d003e3da8059122612740ef800f0462009c0b88cd11539009e5258dc10c321d841df8ceb0c0e1e8c01380c3169e07c446b8cd11539009e1df87610222192c6b5819b19ea2fca007cc770f6e1c447518703198a30fc02c8231093a04446588daf06d633343df8a7319b6244c0ef800b0ca20a941df8ceb0c0e394c3d18761185619b46d88c93067e173c1e986191e1a003c2958a4906861b4c75b8d3d03e637146898028801f08c46628c3f022232c46d7836b199a1efc5398cdb0ca230fc1b586190a3208c40888d3d075a2e246a486070f461d8433681f31b8a19d46d98dcd0cee239c1a18eb71a263c341df8c931b621c44751891319d6394c3c881730dea00bc0078011018601445478147153a376476f8a25007a009a0a3c6190a320d0c1df867d18fa2a7430c86070f4627f43a88749028e00343dc402f8a320d0c75b8f0d192616ac5a786b103e2000446b895b058e3b7c0e183271ab22c02014c029018605bc01782af153a376476f8a250e0a01b46b34029987e0dac28c8ccd0f7e0eb43288cb11b5e29cc66d8b891a9219d46d98dcd0cee239c1a18eb71a26050c78685ab169e23d41da81f10a6a237424a849f09463b7c6b78cf710d603f436e82f50e4e2e7a013c70500da348a006c5ab077e0fb44a9881f167631443d1800d004e009401489df13d625845ca873307e62c74118878b0cfa1e343da87b70a7e0414559866d0b9a1a5c3488a570ed20bb43648a2a8c33010430c449d85d61e3432186410b4231dc6b58c7d007e2a7428c89fd0856252c39943438a6e0f9c28341f395420efc675864b018616ac47a86b1076a14645a78299049219e429a834303e6321c20c80fd072e047c24e47ab9076277a314c231077e33ac32186410f1a18a43228a4d118e300a08bc099022e03f239ac2eb10051b3e33b86ce82fb3c2c70a8a9f1c3a38dc68c8d21177a3a8c2098789118a05f235ccaa115fe1ae2088c5b312261eac39a80b90221066e48983bf020a14fc0cd8a9c8ec303145a946f18ea20a4a34fcb490de105260df8148896b1bc43b04293813a026451982ba83ab30fc62980fd10d602640ea41a7892a2a840b883bf0e0608c43d18059020a14fc33e8a9d14c61a7c54f8ad11616246c5588ab5037612d4364875b0ea226e434e80050526215c0d385b508fe01bc66a89548d3f2a8456c814315a62c646d8419b82e21e8c303874d1926066c348869f05a227bc00288d90fa92b762ad8c7c93e3227c4f84ad9916a1ae2569c47f0eed1c5654f8e150e292b2e24a8aa107da1b8c0548c7e957727f45cb41df83c6077c39a4999846214fc082867d11b200145368998956b08c429f81050cfa23640028a6313330bb416880d58d2237da062c0c501a90a8648f89df132626644f582a09563078c6f94a8b87ea307a53dcaa1127a0bba111ca9f01b6088c26e4a798d3a1d444e086a08447088c11580ea90732a7c12985170665130e41c84c294ef2a7c12985170655296e223844d0365131617583bf09890c2e11f86970616187a523cf0d007e3c2a519c6c918f528ae1688d51037528964fe8a9c80a31ecc33e8051153102c64118bc913a902b605680b106a11f6e40e87da890b254c379848513a913464f784d08dc71b8c5504a238ab60e42106cc3b04191cf649e873d026528763178041145521be6158620906f20dc54d469591423adc437468d8d1a161434a8b3693e327c45644a1b99fe201a039cea300e620645d48e4d1d562f3a50cc70f1c5238c2503ca9d0ff231d24fcc08d165d275e1998acb065a023c48d87a30cc90d5625c835492ab1e8c5b847d1858633fc63747b9857629bc1da46559b9a195239ac7a31c1d16761128143092a05c45c544a1858e0c1c5584317877e35e212cc8c71809095e3e88a9e82c7128412b8a9d0f72058a0dac2590b3905e604d81b482c706f454f855b000231f4157873513fa255453187f913261b2424a83ed18fe06f454f855b02c60efc1c68c7d062e05e24cfc6c1136a267a3dcca6304ae00043b8817707da255454e87f902760a2c0f087b90d9227f44c949ad9b9e1b72250ca9d13fa12840208a9f0ff226b42508041153e156c00087711aae231c04d898e935b156c20081e10ef605d43648b6093131edc682497f8eae2b4a250c4a11539255e2d2875c84af2a6c54c86ed04ad230e24a8c7e80e72f4c5f6406f80e601bc0c747db8fb6230a49bc495009924d60b8849b120d245e24d8a8a921b38a458a48fb954222dc56e48e791c21ab23d8ca990d96070c1188a7b03711e7e31f879f0f610dce54f8be30b160dcc19746df99861b7a367c6cf11c337646f148d79816324c55a45e9953e22d42f448cb902a371432a8dab14d634b245dc16502ce1ce433d48b3821635ea458c4951231060611482250cc9036646c818104a2036420b402d91b20b2401687d49147171c59d48998e6208c413546bf932a1afc5c7488f92a60f9c6ca43d987b221cc64e8af30fd512fe2eb84be836706cc54c4877894a1f521b8c37111b1215654f82530a2e2152432c6ed0dca2bdc54c4837807e30ba405ca9b12f62a72403c7ad0e1a194a3e8c39f11ad1efe53988728f132d6461e473f8a4628ca2b9c6e90ae61e0a39eca390082)) (q (ReplayFast.packedGroup 6 0x2746e7867711ce01ac4e0806f0086236443c824511021dc444f813915923b5c76187a5177a392c71a8dab0d46384c6d184a5079101be25781bb00621b2412a87690a3e216425282c1049e01bc0fd406b9d6e3b7c75184c3172a37146d187d50dba1adc50088d91c26094463f405f8dea007454e8231077e05cc29f87b70f5e19f408286e50f1a244c3c9881f13fa01dc4a989c100d61d34090811f01b2071446c8be305662ae402f40d9895e06ec01886c904aa1da428f8859059a0ae45a5407784621edc08289130c0e1e8c4b08b9500ee08c408280cf156501de3a68c930242173417287d480d7034c067810f12b62f8c46c852f0a16017e2308e25084100f652d85910a6e0d841a940298ab61e8c3c886430c8216843998bf28047008c54e4027877e007c04c803d01f9008e0148eb70e06331461f836b199a1efc328800d101629cc6588daf19b62e240138d3d1a9209dc0b986f5035e1e3402c800f153e0d7c70a894d0fca0efc72982310f46207c4fe8023152a38a43d787b714c6370466c8a3100d602e41c18c2b0ee6344c6d984050b0221e402f847b1dbe25846088b2b15621d4414980fd01aa17342c28c5512aa199c435884d1b9e368c367817c80d7008c02c82310e06003c013878d101605cc0148dc11462298c3db87af10ce27f440f8a9f129a0efc3d181050cfa03ec03580d505da01dc00684871b42069a03bc96116562ac403b405f8ee60efc36581b1096a0b2201ec01900be2baa011c9fd103e00a4006802702e61bd43c680590e06003c4a683bf0462156c27384ef14c6008c1df82310032007c08b803d0251008e01180b907061dcc46c81bb0d9214c4561899312aa0c740f186f10695008e4fe894d00520164381800d1016003c01386f5103e156c531886702e61e341df8231020a19f407d82ed00d6035401181e300ed008e531823112aa04a456180230e9e0a4a03bc75105a20014149406b95ca042c01e4029804e05cc37a81af00b21c0c0078a9f129a0efc1188a9d0876164443385db038600f40888028804f0164381800d001e1e8c035805904620efc44a853f020a25343818a9d103e051c013406b953a298c1df87a3112a19f44a6881f13fa335c23d855b04b609746e088bf0632178a01ec0b91b0e032c08240298b2206fc0e1827517f6308446c860908722fac1fc4027953e0efc6758591005606fc47788d904ca0944147868919b20ccc5e8837f07d611cc06c8c0c801f186463b400d8f6a2a74013800d0e06003c54f80590462334449d89fd02e201ac6564027953a207c0068a3b13ce00a40078a9f077e3104381805900ee250c51d8231077e33ac314803d097a191463681b302e6052c3658027184101de6e085150dea1e344fe881f19a21f944a18a3b13ce1e8c0b1820d0bf225540f187b7034a1794654823912f22174350400d953a0efc02c823119d61e8c40f89fd001a05cc0b88b1d000207ca006c703198a002c61f836b199a1efc32882a50052371402c8231001e2a7c00683bf058621b46898a7311f227f43828f0d1d463104615835f1c2a394c03b86e51a7a32c46a48daf0cea336c2c08db31b9a1b3c0358edf035501de02c8231001e00343818a9f13fa207c5508517077e33ac3d1842b029201dc5cb8733129e2c3c3c841f38f222e5c587406b91f22a841df8ceb13a201aa0d5ceb71c2a37646f185ff0e2a34b47658ecd0c2226d44d986b510d501ae2c3857b07da01dc53785350a5e321c63e858b03761b240358993192a1dc203bc47d1519003654e800d1e161f9475180291b8a1c0c662800b187e0dac66687bf0ca20a940078a9f077e31041af8e151ca608c43d18059103e29cc4a6897b196236bc66d8b8910da01dc75b81ab0f1a06bc37a873f1a7a38a46a486750b0221e444081f3129a003402c87a30e06003c54f881f046201dc0d5878d12f6219c3f28029077e33ac4e381a701860fc43d787b71b8214ac518851f0d4209540a1841883e73b7c48f87af0f6e15cc4878ab11b6637343678e351c962ef43d289c50b0a1b4c6fb41ab93fa08c41df8ceb19ae0974531814908fa231c12d82db117e178a0a4cc030f2101de0a38867077e33ac52d803d087616445f88abb0bb623bc0e1873f0d122fec266403d980a2934463400d953a1e8c01f879100b208c4381800f153e0efc620803d103e051c088803f10ce25344fe8ceb0f461bd40a48c1103560b7c0df813f06fa06ec0c78a630d9201dc3f6865f1586138c0ee85f9001906ae40f805904621c0c0078a9f077e31040a48c110dea051c088803f129a27f428b80290252078c08b8a630ea2066c12883590ee60cb44eb891b108e21040a181f9142504a60a3803f153e145c1df82310f4619b44aa808f157a298c56186c904b606ec09488ef0382070c1968a9704aa09441ca839d05620b241598056829301641188703001e2a7c1df8c41103e051c088803f10ce25344fe851719d6058c1f6830712aa078c0d587dd0292092c4638d56835708c41df811707da298c3a888c304a2066e164829318bd044654f85170a6e388c0888590828f05cc0b88cd682230efc54f87a311b223bc0e181bf01322fec08b853f01fa0d54175805f063a25541968a0f116e2bf201ec03f0b6d00a602c8231077e33ac0078a9f1b522b7c15e829903560e6c3818029163a) (ReplayFast.packedGroup 6 0x38a4729863f187e3c2c70a8eb710d6373c3678e351c962ef43c48ba91942115a035c29d1b5100b60118aa10e4a047c3d187948047385454f811f0f46016454e870504b60bac31f86430c82291c61f8e5306d6207c38c80970ab6155c0738abb0b523b7c6688d3d0056331417d812d13fa16846588daf0c8e2e544ef8a7302e6145c66d82c31b663524202806b0b02008c6e28dcd005a0dfc7518a9f06be21ec4408e151d6e052470e8e371a42392c5de8789175232843e38a6d13062ffa016c0591d6e2a7412d82eb0c7e291c7298a9f077e07f404b86430ab616a466887a30e32207c55d802b0c8216844fe8b9501ce05cc18387f904721c1470a8d3d187e0dac17d8647058635245398cb1198a36bc66d8db300d604b420285810aae277c0118dc51b9a3a8c76f87e1072a052470e8d211d96076c2348467045a041429f802c829317fc6f18dd880472a7c28b83bf03fa094c1cd8b051aea008c261884b0dde1dcc04782b5057a224c7168071023b0474331409784b62a7c54e83bf007e0e1c04b8cd11b0a0abc2418850812f2a7c12d803f012e161c29a8a6f07da23d417583bf071a0e541c3871903fa2a743208643023e27f42d0848b08ee11f45f180ab06760bdc2c681490006376a055c0590d921c040db4097953e3a8c12d82eb0c7e0efc1c680cd18562ce46e28199070e344c61f836b0c761c44434871903fa2a7440f8e53007e291c32086430e0a0d7c70a811f0f463b7c4fe85a113be29cc4f68d3d1962326c0d486470586352433a8581012e32c45398a9f0a2e05bc05585a113fa30ac53782811c2a37146898c3f06d618ec3888869193606a432382c31a9219d42c08ea3153e0d7c3808cc51b5e336c6d98dcd007a06aa055c4ff0a0e07940554097833629cc4fe8a9f072a30ac1af8a6f0a6a14bc2c5828112ce0dac0d486471b8a344c31d871110d2326c76f8ea30e0a3adc02c86c90e0206ec662822d1b5e37640ed8cdb1a46260c04b419b89fe005c6e6803d10f622046ec81ab1bc633142ff8cb91c3a328471b819a85030bdc3af874104cd09963ab82d084b7047c6a241d59942066e7258bbd1a750526623835d1b71025e70a85ed06d618ec689871110d2371464d88750b023b7c75b8ccd10e6191c1618d49188a36ac04b817f03361ad44f68805029232c46d9886b1b9a232a04bc5ed1b8a3b7c2c282d10e2a025c2ff8cb11bc61fac0ea4245954218ac40f88b9036108364088e1c83f70abc6bb8c0d018616d426d866483ef33343df41f394da259a0efc1871685075666d8db483632a844a685a31579069e0fb8bc4833707dc669417d8306187c2b2414b8ffa27f44ce8273067505265398cda82532a844a68d951529048639086f50e2d047e38c800c822f1c640064023953e0e6c01141119ae2253c399410f8dea2a52085cdc5007903f62958a9f122609545ad8aa281cf27f46b640e384aa094c35040d98bfe1ada06ac90f110e214a069c9fd0b422782062c6e513da2762058c2eb0f2102be14e80b0815b051461140778a660f143a5406f985621aa02fc2530a2e3072015c6e50f2219ec320894f005500f66e686ce805727f44514029915a09fa011ca9f04a6145c41c8c1d06e10036011800d154228ec6e0400d804600342ad8cd11539009e4d089a30bca2cac07140238f6a2a740148e15001a008c5508d3d0e06331461f836b199a1efc328855b14e601643d18231007a1b946588daf19b62e246a482770f1a00ac54f851707061dcc6d984050b0205cc01388d903761b242c88eb717e602e41df8ceb018616ac0d7835f1dbe3c347518e53103e1c1402f80d517fe01bc1b58ccd0f7e19445398daf19b62e246a48dab1b863762037c87b1102227c5648ed71d861e945de8e4b1c6a38a45368c8f1b5a1684229861b12aa10843ad81e304aa094c53c405f94e630fc662836b199a1efc6d78cdb1b66344c46c85911d6e30ac3288b891a922a7c1af8e151d4607546e786cf10f6220402f8e1d1c6e34646908bbd1d963b345ff878908d21d9c6fb8ba9033629b4650405f8bea368a015ca9d00b208c41df853f0f461c0c00680231542156c014803d0f1a041454f851700be03545ff817300563adc70a8d3d198a30fc1b58ccd0f7e194453986e5196236bc66d8b891a9209dc6d984050b0219f40d7835f1dbe3c347518e53103e1c14035887b1102227c5648ed71d861e945de8e4b1c6a38a453682ed08ea01bc2d0897511ca1c2a037c23101f60d0453687fd13fa2a7c64788010d920a4c0dd8251133216c44eb406b9b56370c6ec405f953e031406980cf01960fec197402b8a2e164401581bf17ad00f62ad87910c8619042d0873317e500a600680231542156c2ab85510e06016448980290f1a06bc37a81df067e1574498805f003a2a745508d3d198a30fc1b58ccd0f7e19442ad8a7300521b946588daf19b62e246a4827704620efc0b989130f1a02e43a68db3080a15442ab8117007a38a43c9838519d6030c2d587b70da6181c7868e530f4601ac07380d50242047434d811f0baa01bc4fe881f05be249a037c2c9015e02b426f82b308b61082035c9fd0e0a207c5398c3f198a0dac66687bf0dca32c46d78cdb1b66344c75b87b70f1a02e43a6828119262dd46158231077e33ac06185ab0ca22e246a481731dbe3a8c62980fd10d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36cc3d1800f153e27f44a687251a8a2e643c887b7112e05cc2ff8de31b9a371440f891f0986094c582839b16560ccc04781811bf500be1f38c330bae280c025802e80a30efc51e87a30e4a266c50782d90bce22d404e8755148a143c1c48b090186014206dcdcf1bc610a2065c5191811028e382881280771e74169400d8e4a00ec00687a30c7e1e52044c3db0c2100ee4a6803b0dca27b4322403b929a06ec392800d0f46298c0d88dc1011201640dd8725001a1e8c0248c8314c625340d882ef1d4637042958f0b000e003c72981ab14e632c437a86ed007630ac0658a9f04a61bbc40188ef1bf615ac2c880a302a22edc66740cb953e0d7c7148e15187e0dac0d48647058618ec15287111a2633146d78cdb1a3604942038dc50cea160443c88811dbe2e4469e8d451b9a00f411b8e351c962ef43d289bd1d562ea41828da310d63154629830b0e860732044cd1d0f3607643de40839c4a236201dc3bf153e30cc1cf82ab010628ec4a1853b155e23646a2899b0cae196c2cf803b10ed020e065808312b2266a041ca9f073e0efc619822f045a35144cd86570cb600041418083153e00dc62189af01b608ac26e80eb173a0c5442b40838106165c4f78ae5038e0222065ca9f020a1644065895e838f2fac6104083953e0a7c2528c1915ca020c6c341bb929a1c94006896b036300fc6a241af894a106c4668608835b0c1461441ab82e62e4a0d3cd290eea349a084cd130e2204220cdc7051b55066655087250f31061e5508a6314f505f666d8d3d1b6505ee6e28da30dba1ada0b7c90d1751055e54f8e1506be31320a4cead1d8a04fe78688f90d9904767868a9f19422ea447c857e8213188469e8c4e816f191c05b8d0e8207313c30840fb977a3c3467440f389620fdc01640cf8752205a055c9fd191901260d781ad0f3500b60b889168013001c1f38009007e3592004c719023e1e8c3ca4007800e0024321864101e600b4004863f187e0dac72986410c86001c4898eb7023e1e8c2ad8d3d1dbe16840908c51161e30ec21f8cc50fb2289c7148cb104ee0bec38c8a731b5e191c689871719b60b0c0b98db31a92101454e8cd113fa3a8c4ef8b9500920024016855b153a27f402c80070c8619043d1811f024210fc31f8b0f0b421fe411c8b9519a230ec51387190e2e05cc1df82eb1226181c055817b0006099c0848ae508a60b241278ae909d62f1c67240ab801200b42ad86410f46047c0908c3b0c86168454e89fd13be210c2618059000e10fc31f8b0f0ff208e45ca8cd11d461c1469e82eb187e0dac6288a2705f6191c1618d4904ee29cc6628cb11b5e336c6d984050e321c5c0b985570aa2291c4898607067e174c2ae8529126205f46ec87c51b86339c05582b9019e0efc00289b315de2ba409f84eb19ca2b5c04d82c902060c5c08e40cf85a2050c48382dd1b3902ae53982fb187e33146588daf19b636cc1b58647058635246ec8dc30b42130c11c8d13077e3b7c72989130c0e3adc5a58d7507460b341cb8e131856198c0188dab052e175415482a10d9202ac0b781c110d6076c6e78457140101266e28b451b9a0cfc33b88e70ba614a40be85df10f222040678dc514e632c47148cc51ca618fc61f8a470b6a195c3268c2b18aa21ac6d186dd0d6e38d47258bbd0f4a3b0c4538ac900923b5a067c7df10ae26e443081cd0f461c6402c809d01f62a744fe87a300b202744f68b57153227bc3fc8a070f8a0cfc420883d0ba614a430f8601047e19bc33182eb15da033c1df810281f70c1c262879081e72b4c55040499b321f52016c007005a012204bcaa114c21e3a024caa1147a3702016c009007e0bac0168add077e361415786e2805b00243208643153a27f405e80090c7e30fc003802d196206a41b58a9d103e190432185a113fa34f41d6806d0e6a371432382c31a9219d41df82eb071a277c4f78cd11d463b7c38c8e53148e244c75b811f00b21f640d380970092038457640499bb218fc61f8cb103520dac1d683bf0e6a191c32086430b421c643888d131ca6291c17586071d6e1e8c6158049030e1d9c35a81cd0c66027411f8d5d01f6040c3318d59045e08b407985b50386282c0ed4127938e2e4a04bc18312ce16146b48017040901266e2836b0352191c75b858505a217b43f78d23047218cc14a8c550c9a213a016c6410c8616cc4f68ac5104a2ce4260402395b22b4a004c11f0e321e8c3ca4007805a002408f802315421c9454e802d0c86190423f8a6300922a7c0b88af10736246c3d18b9312d61e0c51b89fd103e11ec0034009870e208c0168049153e05c4578839b1236008c5508a630c86190423f8a9d0e4a047c3d189fd0fca09745c9847d000f271c18388bf0b2e0a0c055864d0d42071c43088871112001c00485728093008c5508059005a18fc1758a630e4a047c5428d13153e30fc1b583bf0c86190423f8e53153a1c14785835f1c2a3b7c66883af13fa207c4bd8ea3198a2e545cb80bd036204b45fb8ac319620bec69e87f91c521b2453981471b5e191c4ce8cdb058636cc6a484050b0221e4440814902de025c615839f15ca012404488ff1ac2110445980370156055c0938222829338a454f8e5306be385459c8dc5007a373471a814903a905be62a8c53174a1ca435a830b19be00140e688d905921dac09f8796812f) (ReplayFast.packedGroup 6 0x34011829d153e0efc6ba80c101860fc44fa81870be9008e041802312f62a72011c1d1077e003424a8171004e008c54f808314c6001c392894d04ba061c5fb80570c822bc448d80d3001a008c54f805715e2246c320808314c625343928bf7004e061c12e849502e2001c240847b153a27f440f809e81a7300c6328a9d08fa120c4fe809f813e1edc0c28127060e1fe42cb899d0ace10cc2da8cbd08ea329c3ea409f953a207c3208dc11462061c00384d704ba1f944a68595092a05c453187250f46027c4e389e519c200ec2b986cb0a3e10cc3fc82c70942163c31e81450e8a138c3498cdf05ba01ba04fc81f0c821e8c4f0878d060e165c45f82830c9a16c4364885903721c743e1851e80af020c0138dc11462061c3f28023000e1c943d1800d13122b3c5b389d3139a271c54e851f092e10cc35087f30ff20e2c50787e912aa146c14b85d4804f020c01f844900462a7c00683ed153a27f4041816302e200fc2ad8a630e4a1e8c2ca894d1a8a283c70d8acf16ce1edc16c85f912aa271c0fd8057004e16344ce86c9063a24a412f4057877e08c40b884950ab60fb454e881f0a2e015c4a6849514c60ab4463847d026e307c2b684e304a2038c04f8d2b0d5611d202bca23091a07741ce8395095619942da87d500ae0c8a011c0831b62008c30c8083801a2de438c808302a60efc0068aa10ab604243208c031046034c54e41098b6e020a069c6e513da034a041c3bf001a2a842ad87a302e2020c3258b3913ea0a7424d829f0fea320c0608a9f03f2321c2f8860712360e5c01686690cca12ac12086730b6a015c3ea4083877e0034550855b0106300c6c282af1542156c3714083827e2a7469e8c2b0c5a32c41ec864714e61e8c3be8cc50fd6336c5c48d491b8a36cc31d82a5193619d46e6867711ce07544fe81a5001a2b9c2f08705128230fc0b88eb71542156c7298e29092a08146ec8a9f1c2a378c1af85870bfe29bc0ec8305194a2ef45d486b508262d64084889f0c2231340a44057838206841598057010504fe55089410f461df454e870514e630ac6588cc51a7a00340b88eb70ab6394c7148ea3092a0814316863b07b2191c1528dc519361fac66d8b891a9219d46ec8c4519ce125455083ed0ab623d47868a9f1c2a0d7c2c38db31b5621e429a8d131b9a38d44408de31c9617fc5de83050f4a2ea47618eab114e04fc5408ebf109232cc40b8ed30c2219640ef420595061552037c06f1539077e61f886b0a4a35ba0c1c63f0306077a0ecce2903b107e61d085510721076645e81c71c690756714887d10f238d41af8e130079071e47086b68363315434b8c52833724ec37c402b8f421c6414d802a82f31bb450286b2801b00343728a9d13fa1ffa037c47518960b42006c1791b8a376469e8cb1163e074461f81a90c8e0b0c6a48c450f4601bc54e870506be29cc38c8e29001a392c71a86a30bfe378c6e68db319b636bc66286ed0f661c5a006ca9d02f233440068cb114e601bc1af8e290e0a376469e8d130e222c7c31d88691b8a326c43a81d1187e06a432382c31a9231146738879077e3a8c7868edf07ba394c5de87a5137a3aac5d481b11856066c3198db31b9a378c2ff8b150c2221ac4b28cc4833700347868edf174a1ca40cd41b1877e334440f800d13fa1c647868edf01722cfc1128abb022205cc621819b9a9e1a5455083e71866050c550851717b606c45834179853e01bc54e800d1542094c6688cf3178201ce060817880df38a47098dd9153a066c3828dc51a261c446588b1f0c7621a469e8c9b10ea16040e88c3f0352191c1618d49188a36ac71a887d19a23a8c7298881103e29cc00689fd0e323c3476f8abb1a2a33146d78cdb1b6637346f185ff1c3a22f40ea8e3100e62ef475b86110f4a26f47558ba917b6391c0f881ed02220dbc1b4816b02e632bc4df872900dd066e658829f14e6003476f8e53038e2bdc6158ea31a7a2c7c0e88c3f0352191c1618d49075a384c54f87191a2637647868e291a2a33146d78cdb1b6610140c085811c6a21f444081bb1d6e075406d886b18aa314c5d287290d2e353c0cd41d59c5238d443e88811c262c4c54f41c799a22a720ddcaa1179a356c5ed41b183da05aa0cdcb2d13e106066ec8a9d1b86066a082c1051539054654e8433133a264c139837c820b32d444d406781722d2a017c6ed1b1d00363928a9d001a1e8414d802a801b32c458f8a73001e2a7c1af8e15153a27f46ec800d1dbe38a469e89651282331417d8277187e36bc3238cdb058636cc6a484051b86066c2c08e3510f2392c08287a30e4a00fc3c881731a8a1edc1188b99153a003c54f835f1c5234f46588b1f12ca0bec32382c31a9238546ec8a73128230fc6628daf19b636cc6e1819b1c6a392c13b84050b0221e44fe8a63129a1c446898edf10ce2fdc1df8cd11d460f740178eb71ca62ef43d28ec3114e019c54f8253160a0e6c19981f91bf5019e6e287e50e0a37346f185ff060a2ea4755806715023afc424882f102e0b8c30883df189e306c4148ed302863b2c7668b370cb2325c2fb8d2b08ca0b843b686b5188221ba082cf0b030e3704751852b146e28c41ee8e53177a1e944de8eab17520c140828641103e304455e87f9086626346e68de30e0a17fa082cd3d12ca0bec5398941187e32c46628daf19b6)) (q (ReplayFast.packedGroup 6 0x37147518e151bb233fc5de8c59062e3b2c6ac858508d226d43948a350692103443d828110920f744528b5e862f2ef47518a9f06be09ca18accff189e385c1ed42979b9a3b7c7518a951c5207540ec8e5306be38c44408bbd052d0c4e68a8a98862319042d0430b9542299418543059dbe33d4182430b915e1402184c25f0e8d0c1675182899c520d7c1444187953a24940c342a1877e2cfa14bcbab1d56099c540882f04360a5a144c879054108ae1158288860332fc40c8bbd18b20aa643d8bab11023aac4528ebf1db20aa2155c25f1d56082c13382aa85ff1044139cc591dae20bc43d8bab11023aac1398ebf0aed0bbe40c82ee85ef3a8c70e8e3108220a6462c8281114a205c105881507ae313c0f68d39105e272c6cd415b82b6002a17aca9d0c9e1a62160cedf105d08163708205058101c6189807085df316c12e42a59b8637340ea8de3110217fc44f81d905490b9638286a285c33aac12e42999d460a6212ecea304b90a8644082a085bf1edc48842db894a12fa16bc2310e2d0a3e1af887b197e0f74147428985120f7a12ec25d150220bc0f68297852e0f7a169ca731b210b360f68bff17190aa610582a8858307b41eb42b5847e38c4440825b056907ee53981fa857321e46d5888113d20ad644f8bbd19f50a66755829881f721e44f4888101f50aa615483d6854b082c5de82a507ad0ac65c681ec85573b5c1ef82a9905e07b2152c9c903d90a864f4828e85333a8c12e8a81105e07b41eb829785c60a56452825f09523ada149ceab04b90a3e44f8bbd045631641ef8ed7051320bc10d4283881a392420742819c8e1bf213bc6d71da909d64548ed484e72d64450426796b23b1212fc7a5114109763d28ec484b738dc726423f9c6a21f211bc63b10d108be31d82a484573c2c41842239e1620d210dcf0b1065082e7868830840b3c3441a41ed9e1a20ca005c6c3074a2c7c66687eb193a341c5c48d49188a36ac71a8e4b177a1e947618d1b185a37346f185ff1c3a38c47238ba91d563afc76c86e11836002c152886d0cea160443c8881114a0b8c1e185471e6d075e2d084a08243048454d41a195a62a820ccc275154106260b3870682db05b454c41759bde2a7a0a9cd2f1539017e02f8a9e80ef155c03b41498f6e29a209fc49509a104f645d8a9a82730ffc2e441178f3e2a6a088c5951535027e24c852480df07840ba403b905a0c02015c11f0f750026004800d1542253439285a30c5622e41838a65039628c451b8aa5153e0e7c54e815900762a7428f821f048a12243854009801a00ac00487190f6a086c2fe84e1060e192413540578f6a18fc0a940498636256c0c486f317f100260158a9d103e00242ad8abb0e320034024801c801301bc02b8a9d103e00ac55d800880af00ac0068a2900ad01be4f6802b001a28a405c806f153a207c17f831b1aee2b2c63e405787da23d402b4009801a002426b801c80eb12544638914805701d409c8c3f06d601d475b8a9d13fa1c1440f8dd91c2a2a7c729806f1d46003438c8a73027a3714003819909ae1eec2ad85a9111a222c0ee8edf172e00ac69e82771b3e044465882fb10ea35643c6809f0c8e160409f8b89029236cc786800f034101d654f8199153a27f440f855b172e0034037871900562594088817300ea00fc6828117027d01d654f8e2301720f9c28b839f044a27e404681431886092c56a8075044a356c0f6803302d6075a03ac7d304161114034807483330e7c0068199001211b464341a18342348209eca9d103e2a7c28b84a510aa094c545813d05ae2234385406f80de334454e41fb879621ca0fcc58110f507a613486f503bf1bdc291416d82da05340dc4199879e3102084cdc50211061e51087f080df0034037855b033101be006818700de2a84532831080df061c006806f103e2a72037c06f11e6181406689130b2501be0068187001207a40ef89e7153a27f454e8d4b18f21b0403741e9953a1ff405c893b01e6207c4f389fd0f9a0efc63c8433188207a44798605078e164a0f4c90b0d7611d20c3c00d153e0e7c0c38009153a1ff424489fd09b1077e006871905122a1a0eeca6d03e6360a0e8c059036506866e684251c3905663db85ca82a716ec34286808293344c38886ea80931e8c26b8117009104fe37b86f5103e1f943db87af08de0c24183896116fe1fdc51886e90a3e24743e04139801a001c438413789ae1682093cba10d1e1a32011cba50e522f5a007cdc5153a37643828158801b008c0068127077e02e4568800f153d049e0938aa10046003405c8add055a0abc37141279542156c00641099b9a1092066c0b90199034e1e6874a81a3344c407409f8352336c6d78c311989020e3db851f1539015e2888495077e02e42ad81711bc21bec19c847d040e2f8c6bf813901a22d32028c91b073620744b44027889611346a982c480470034028829d004603cc0418725129a009c1758da1153e298c317405180460034041849507ca009c01f8641010625340068023153a207c0b883bf09621c94531800f030e25ac2ca8a9f16ee30cc26686cb04861ec411882830d3a049c35040278106008c4a6800d092a05c41f283bf09621c943d1877d0f221e5400d86f70dea08c4365802702c607a40288a9e804f0efc35c8a9f184230cc53784cc8047008c00780828047) (ReplayFast.packedGroup 6 0xd7c70a8c2b0c5a33fc1e58dc51a7a326c68981fb1a9219d42c08e2910f2220401f8af1072a002c2ac809f02e22a744338a73028630fc75b8065153625ec54e40659962325c00281db1b9a00f408889e9198a2ef41588c5914d606b418440459536000c3218a9d007e1cbc094400b9c2a30ac67f8dc504ce2a6c0018d3d1a26298c321864108fe394c54e886714e6050c54f8527187e3adc3828ea31bb2002c54d8003007e190c320847f153a066436289fd0679002e714835f070e25ec65880050212309475589fd0222120c75f8cc5145e106469585f704a21ad46ef800a80073a8c70a8a9d0e0a37646e28c2b0c5a33fc1e582671a2607ec43688750b020dbc6588125001e000c714823f153e0d7c4f483dd14c629cc61f8eb7008a3a8c70a8a9d0e0a37646e28c2b19fe099c689836f1962000c7148a9f06be298c5398c3f1d6e0fb462489fd118634f4128800502123874718894d022217dc6958cc50d6a0ac4308881705023aac6ef8e5302b5011669e800502123874718841118b222944fe894d022233141588611102e0a047558a811d7e088c18483df1d963b3410d85f71a56119c37086b51bbe0dfa001ca9b1ca638541b78cb1024a003c3978d130006099c54d8a9d1ca61ff470a836f1962049400787051bb23714615862d19fe0f2c68981fb10da21d42c0872f14c605c45398143187e3adc1f68c4902c627f4461881f1a7a2e6438f8255000a042470e894d0222056443f8045076233144d8834905622cac65f861106362d1440c888708ea0c5c1fe8065068e283a001cd3d07e2385400281091c3a2a743828dd91b8a30ac3168cff0796099c0fd886d10ea160454f8c3f1d6e3a8c1478ecb1d9a0d7c4da89b310f61ad444083e1082a000a1b7ca9d12f62a6a198ca9f0cb2076c1a280eb072a0cc21a0cc2b0fd633fc1ec8d071a360d02001cecd1d96119c6ec8eb71b8a00140848e1d00060eb21b4ce3f06de0da459688d111b20ebc43144419a560b42001c61100061bfa21fc4750b790c6e50986a1138e2e8a0fdcc3f185618b467f80bb18de386418d81fb034e344221dc58504e506b60d68ebe88732a8428c8a0c886f16cc4d5440f8f6a0612206c49f1b75101e586832287a32fd44b8822907a1100e71482a501f609ec6164055887a015213bceb71d462ef462c825d114a3aac105816f04ee0f7a1fdceb71d463874718841118b209744528eab04160a041ef881704ef07b44178ed71a9e000e0018276842f2a7c0a185270832094431f88cf0b7e0644143808b06e6085c4ee43f9953e149c3e3877305910fc6032862a87a3023c52143c38dee043a0e7c91304ce3b2c1e18403039e24b42da856886bb089c251839d0a250cb654f852701160d7419643b99226246c3e3431b8c5a33fc05d8c6f1c320c6c0fd4329978212941298329002620221a0cd3907710c8e3d386e5159d0ae625281430072233446f8173174506a654f8e1506be0ae2092ccff187e06a46838d131a3630ac31680bb18de04941e883410829001667f8c3f0352341c68d8c2b064630b432980050b721ca420a423b954203040618d5b04750fae1948c0709ee356c1258c7e865302141948808869733fc1a543db9542263c11d434b8f5a0d2a191c1a91a0e30ac68d8c2d0ca6069c19143d394ce05060a0871308350d5654d835515310ee661f8c2b1b160d041dc43cd953e094c1cd85f50b4e0fc21e5c0bb045d015602a893e8793254c58b8c50878f244c301868311ed0f0e5ff858500c208a45fa43af84521e9c0c84277973e09da085cea31d96105c144825302150eb67518cbf10322ef45d58c591d5608ae4528a8104550e8e2d0873a87430e6c2d34393872a0e4a1c2c1431bb90e0e5668a810409046e6dd841f023618221bfc40904e90dc661f8d1305610db668b8df086b3149c47e4343886e110c20f427784ee205213dc35f04f62a7a13bccff1ab216144e58276862b3a8c54f8e130302387411f8e311102096c5de829918b22eac45282cd9c7a38fc1b7820b12120b341eb43138a12331a158ccff18561fac69c831484f7069c5a38b6c84cf05e454d425f8bd60b420f5ceab04ce097c10583d70bc20ac20bcc34315422a7454c835903d6156c40f817884cb37146ec8c45153a1c14550800f0d46384c084801712dd07ae54e831306b207ac1a18913142233445bc8a99140a1bb466887b31542278c42e8139191507ae54c86ed06da0d0c550855b06da0d0c5bc8a9d06b20d0c550836d03d60ffc2008d4283d72a643d989490b8628240f586c719160dc43f987f9130a2e9c13d826486e32a643d989490b8628241b88c8a86db0d6454c86ed153a24ec1b64371876a1fe45378ba711210d6654c86ed06862a741ac8aa107da2a643d9851916f232642ad8a6f0a0a282436381eb04f61d5c16887f30d7e31221acca9d15320d566be85a886a73aac5de825c86971c341e840db81b638721a1c11115310a0e61f8282868306c470b428385020a0c3948b2c831712540a18963031616d42a44315997605fc18a433b8fc627cc35443099dae0c2219cc4291c3909de69c8a35189d002e13b800a814737640518a9c84bf178412f43238d6a1052189ca9b06460c4c54f8a9d15320d6c19c87310d150ce62d48a9c86470c4c3978a9a86371ca42dc431984aa2d1218bca9d0e0a))) (q (q (ReplayFast.packedGroup 6 0x13843fe8913185618b467f83cb1b8a2a8469e8c9b14e6207c4fe8edf0a3230fc75b8ea31a2629b4036863903f6058416a835b0c8616bc01d86f709ae352466287df021619d45c38cb1000a0ac46e68a6b0cee239c172812b1b2e04fc5d189eb14a60ddc1f5871f10ae384c35a82d110c238741d48603029232fc40c866b024e0bfa095ca9d00062a841338d3d1a26146454d80b30ffa29b4062891313fa01b437b810b196200140fd8d491b8a373433b8a7306b6331461f82b114d60b94615862d19fe0f2c64d867511ce00ec40f85af0fbe2e1c16a8e530e1e050c76f8eb70e0a3a8c3588dd90c22387c65f8bbd18b20aa440c881b1c261ad438f8b64818b3854615862d19fe0f2c6e280031542099c69e8c9b01762a7454d80b313fa03142a28cb107b231bc6a486750b0215442ab8a9f14e63b7c61f8eb71d460d7c68980051b9a00f443d8e531102033c66282b114d6387465f8bbd18b209744528eab04162eac1ef8819025307b44178ed71d963b3432c8467136611946b78ddf0751033e1ad85a8818b000c54f8e15185618b467f83cb1b8a099c69e8c9b153a02cc40f89fd1dbe3a8c0678e2906be344c0fd8d490cea160443c80c512a6277c4f68cb1000a00f44f483dd0212387471884111ca60472092caa107e6356c2d5809b07b503160678e29153e0d7c70a8c2b0c5a33fc1e58dc500062a841338d3d1936344c0fd8d490cea160443c80b31dbe3a8c630800f018a27a400b83dd0212387471884111ca60472067ce531c2a30ac3168cff0796371400182671a7a326c05d80b3153a27f440f80cf12a6277c4f68cb107b231bc6a486750b022a7c5398edf187e3adc751835f1a26003c65c8005198a04241588e1d0c220c02085c81f13fa16cc3d389ed176a276c12a8951129e1084587871f0369033e70a8c2b0c5a33fc1e58dc500062a841338d3d19362a7c68981fb1a9219d42c08c6114e602cc76f8c3f1d6e3a8c1af800f018a32c400b81091c3a32fc68b8cc50562184440c841118b2394c15440c5953a02cc4fe8a9b0dca1ffa059c267153a000c5508519187e3adc3828dc51d4630ac3168cff079602ec2ad83ed018a244c0a18a73092a31244618377103e34f46ec80c7177e326c43a8bb519620f646378d4904ca311467380b300062a842ad80cf055a0abc37140cf84ce2a7400180c502e22a6c550855b14da13843fe849507da0ddc489881f176a312446180c713fa050c28c83bf0aaa300c3988cb718021c7c1838c5d08ea2e8c16e8286816738a42aa8c990a6a08fc68981e11296005c5378dcd021207641ee80b30c16033a059ce131c3a38c468b8cc5056218446e5881718b2229405985b50a921f7c4e18ddf1a560a0c2ef86b51d5610241c140b383ca07841df8171031e2a3c46e88d9014e089c0f381ef016633c2067c32511a903160018aa107da156c54e8267153e1a2c4a583b5028605c424a809f0c16230c246881f025608ec12a84db176a325c6a68065876e0e4a022c58b07f1000e001894d153a207c4fe8edf187e3adc6e282671d4630ac3168cff0796344c53181fb10da011448981bd153603147008bf113be1cbc63b8abd196225845ca81471576331400e8aff13d6287401f85f3028629cc09283411c522e6469e86751b9a0ac433b88e71ca629ac0bd81d5110207645de8c59114a01941b48631009a1edc49c4065819e384c0328e311c3e1842032c81f1dbe3adc469835f177e10ea022cdc5185618b467f83cb04ce344c0fd886d14c6000c4a68a9d103e27f476f8c3f1d6e3a8c54f8e150a4e2a6c0628e010e5e32c45ca8cc5028629cc09283410cea373401e858100ca3a8c70a8dc5185618b467f83cb04ce344c0fd886d00062a7440f89fd1536031465881250cea1604539894d1c0233141a0804503aa373461f8d3d056229ac33b81d907ba3adc54f835f1c3a38a4718841118b2229476f8611102e0a045af8e53109101961228e2903aa394c1af89e90512042c4408bbd1d9a119c69585f718b2377c35a822b0daa019475540cf9c3a38c47518eb718b233fc6158bab04e62d7c2c28bff109206c457180ce80cb29ac61240559ab2353c445865f065901160018a9d103e27f4133872f007e2e640a1894d13be27ac55d8147172a25845f88e010ffa21fc0ac8b7f05462cac28f8aad097624745278a511106132c2af85d1067e05fc5a281e3054e0e2c47b816704c1000e0018a9b18ee099c0328171153a219c0a18045077e2a6c28c83ed18921064063812904520e1414384f500a904a61338003153a06f40228065153600fc48983bf02e20fb43308c4913fa207c5df8a0f0107219c0a185190832010401f872f14c617ec2f985e701060c7c31a85e9120a285c2204083813a050c28c8419018e00fc3978a6306a20d3c18e84f50e3e0e14168893913661d4c4ca4065953625ec54e404584ce2a6c001872f14c6244c54e87fd078218e40228a9d12f62a6a022c14310ce05c402281a10c5e0c2c41086430b5e254c55b87df13fa28bc12a80c71bae1c7c61a8df905a20df416e8229050d011654d8639115e1ff453181bd1226198462489fd103e1c7c6eb804518920fb446180c710ce05c42ad8a9b007e298c39783c1064a321c4a583850452283a022c7cb171e1f3a005c7af0105000e75182671536000c7298a9f008a) (ReplayFast.packedGroup 6 0x2a740018013153627f40188d3d193602ec0628cb107b231bc6a486751a0e29cc01280cf198a1fac4038dcd0cee239c40f85510aae050c76f8705153e38541af8dab10f602d44a9848513be247c5ca8c9713d60cc40738a9f06be385454e800301f63adc7518cff00ae394c68988811a72227c10583df03da20bc76b8c59177a32fc70e8da3189e1c242c18b8681cf02d401285510aae099c54e800300262a6c4fe8031028603144a98b95103e121464b8331185618b467f83cb1b8a34f464d80bb19620f646378d490cea341c53980cf198a1fac4038dcd0cee239c76f8eb70e0a3a8c7148e53035102d6615862d19fe0f2c6e28267153a000c0098a9b13fa00c469e8c9b0176031465883d918de352433a8d0714e6033c66287eb100e373433b88e70e0a38546d58a9f06be21ec40f8edf1d46344c69c80b50ffa015c5948e53021222144408e1d170e32fc6278bbd0c220bba05ac013153e30ac3168cff079637141338a9d00062a6c1df89fd0f6a00c469e8c9b0176031465883d918de352433a8d0714e600940678cc50fd6201c6e6867711ce15442ab80fb0286170440f863f0a323adc7518e29016a2a7c07d8edf0f6a170440f89fd0c7e1c145ca89ef129e16845d386171c3607343d485a501c60cb472981a91d9a2ffc4c0897d0ead02d620f810b0e622e9c396854f0ff2253c0738a6f13be247c4ce81730f0e27ac4d8845f192e1a1c15980eb0169042e0a18519083e31fc063893911d60e1414384ed188d02d60478395065d009654e800304ce004c54d8c2b0c5a33fc1e58dc5077e27f40188d3d193602ec0628cb107b231bc6a486751a0e29cc0a18edf0b82207c31f85191d6e1c147518d131a3600940368e29019e33143f58e53100e373433b88e7016a254c2428b95078e376408482a5062a073c5ff84f1188d02d654d8e5301f634f476f87b50c7e0ed42828a6f1c36045c3d480b481f727f44958148816b207c4fe87051b8a376413284031d9a2cdc4b98921016a0bd2012c5190026344c615862d19fe0f2c6e28267153a000c54d83bf13fa00c469e8c9b0176031465883d918de352433a8d0714e63b7c40f863f1d6e1c147518a9f1c2a0d7c2c080cf198a1fac403803d10f603ec4a983f307ea12144ef8b9504760494085881f0c7e2494536814b1aae1c2c012891906f9042e71489e907ba376408483fb15c60ee462382f709e20f4207dc81f15362a7c1af8e150a32344c0628d3d1dbe18fc75b87051b8a3a8c67f85051c361ea408587811ca6220407d410b9c5227a41ee8dd902120fec571832d07720c6417b40fb953e0d7c70a85190f6a207c1dd83b50a0a005c53781091c3a32fc5de811d124a18744ab870a818b1ed431f87a70dca0ba2018c7b50c7e156c1f685051c3608a43d38171092a22c42da80311725004e009800304ce2a7454d863f14c61ed439789fd103e25343538867028e233c0a18c97009a064446e80f1172607142da803101660fe4062814f0aae13e410b40c582860efc28c8a9f07f20d7425c83950566311c5bd837b133902ce0de8509157900c60a1851907da31244e388c304aa031c2a483b9050d004e1338a9d1536000c39780570f6a1874530863f0a32207c4a685c10d4e21fc6ca801d10ce051c4678a9f028601340788e1b0eba048c4ee837a8007344c67f8c2b01662a744fe881f04ce000c54d810b12a6277c4f68cb107b2341c5398aa11a7a004c1e48cc50fd6201c31683cb1b8a326c05d8c6f1a9219d46e6867711ce031455d807b0dee00740ea85510aae3b7c61f8ea3056229ac0ec83dd1ca604a2009cc2b0c5a33fc1e58dc5000634f464d80bb01662a744fe881f0216254c4ef89ed19620f646378d490cea031476f80131a2600146e6867711ce07540938dc51a7a02cc54e89fd103e042c4a989df13da32c468980051b9a10947298ea300062a841338d3d01662a744fe881f0216254c4ef89ed1962004c68980051b8a30ac3168cff01760f646378d490796326c33a8dcd0cee239c1af835d1c52031476f8c3f1d6e1c1417280fb1d963b341a284650062081c09541279c2600f40ad84248027000c550810b07e60fd43b88953018a244c0a18a9d103e27f41338a9b0a320efc536806d02960b5432185af007616ac6ad87df0406026c00982d10ef22a9c04786150d22113a085cc2b0c5a33fc1e58dc500062a841338d3d193629cc54e80b313fa3b7c54d8c3f1d46049c68981fb1a9219d408585570aa215140678cb1198a00141588dcd14d619dc47381d903aa0f747298128821730ac3168cff079637140018aa104ce34f464d81271a2607ec6a48675018a29cc54e80b31dbe2a6c28c8c3f07760ed42828a6f02c2244c40f89fd0b661e9c37289ed021610dc2b089db10ba04da0b0ccb1002e0584093800315420d741da853511ea30ac1338d3d1a2607ec6a480b31dbe2a7461f8eb70e0a001409541619b9a384c33b88e7007a07540ad8da30562345466241299d6e3a8c67f8bbd18b209744528eab041605bc09483de82b738a475181d91c3a0f747188e531d6e3a8c5de8c59114a0b34154412b86be38a43168cff0796371464d86751b9a19dc47388791d46394c4408dd902120a940ec8ecb1d9a19645de89b308ce35bc14c8ddf082a040e081816e824f02cc1338a9d00062a6c0628e530e1e)) (q (ReplayFast.packedGroup 6 0x350a045c82b174d020e12483ef092501d654f8253074101360018a9d04ce2a6c02680751226207c14f84a5037a30440a38abd109a0b642b08919059e202463b4075903e12940a18a9f0a4e094c1cd856f082e254c338892f1822051c4668c97109a212c1df83f902ea2c140df80f108c6117404883571126023c1d7822715560af40aa8c88809b099c001829f15360f3402680f318ed01361338003053e0f3454d804d12a60fb43bb404d84ce05c4001804d153a0a7c1e681bd153625340458267153a000c54d829f079a05c42528143009a23344fe8075077e2534489829d0e7217ec45a819d145e1064531877704aa0b3c5d78083116216c4644408b860e0f3425281430e5e298c3bb8baf0a320c0c5e08b39049e287c1c24075929a22bc530814b01da28bc13185f705ba0b4401d806c809b2a744bd8a9a808b1ce445c877e80072a741338003012a01d4550851907ce2a6c31f87b50286207c2e0804516f2013431f892505be18e430e8913103e050c3da8aa10a322834398876f022e09ac49c88eb0f520c1c3ec8a130b4a296428f404d9aca14dc2a88557141a0c8c398893911d602cc4f78a530bae183c64b804d1b76114421a8ae10ae9011604a8a9d04ce000c03a8a9b0c7e170440f8aa102861ed41f38a9f0646022c6b285030aae1cc449c88eb016627bc29085db05e6013402240b393fa277c4c3898b05e21682045c0c5154101d654e8a9b012a022c0018267103e02cc31f88cf0d4e17043978143092a23742da80750626295452f80b5138e103a05ac81f0a12244c06a8853098e22241fe8a9281173714615862d19fe0f2c05d8267153a000c04a8a9b153e02d405e8cb107b231bc4368d07103e29cc0a18e150c7e344c3da872f119e346c0d5808b12a60f9c4978cc50fd60d2c69c86750b02032c4f78b11009a09442dc8d8b1b9a034c212408b84ce2a7404a800315361cbc3da81ab0c7e233c54f80b5017a050c29380cf13de294c078804d08aa0fe41ce808a819f2a7405a881f1821032e40f8c10817b170440f86e5027a2e0a05aca9b04ce02540018a9f0c7e0f940b88495013e1b44353808b82862a7c17985270f6a1cbc46782870322022c0ff805b043201a43e48373077a1f9a04ac267000602545508a7307ce146405a8edf187e37147518c2b0c5a33fc1e58537099234f468b8d13193633140fd8d490cea032c658801705623734535867711ce03ec0678a9d012a2a8428c8a9b016a000c1f385370992345c0a1881f0c7213844fe8abb01d62c3c05e830713de294c26b8899068603ba07dc1d503b20f747298bbd04ba3aac0b7861081df10b40e840eb89c20c1c03140cf9d4630ac3168cff0796371404a8aa10a32000c1f38a9d016a14dc69e8c9b04ce344c0fd8d490cea132406580171b9a19dc4738d17198a29cc61f8cb1056229ac1728a9f06be21ec70a8e1d197e0f7476f8e53177a09747558bab10321842065ca9b153a02d440f86e513da018a04ac0cb153631dc54e80b5012a0efc13380030a320f9c1c485370222033c4338a9c819f183c712805d11b2033a02ec3bf15ae0174136877081cf12dc10340cf8286207c60888670686051c529842d0371032e1338a73153a02d440f8a9b1b8a30ac3168cff079602ec54f8e150196033c65883d91a0e31bc4368d3d0222352466286750fd616044038dcd01ce034e6e686770e5e387406940e786e2368a069cbf115760a5a065ca9b04ce000c05a8a9d01a6155c08880cf0195034e54d8095153a02d40018537153e3604133836d019e0efc62388d9153e149c0a1881f10ce0d0c0a380cb096e06e204ac0b51536025454e88c90c72207c55e409595362a7405a872f048a2a6c04a8a9d016a099c00185570222033c065c3e7153e149c0a1881f1822219c1a1814714a6032c64b842d0ac606e40e183f8812b2a6c54e80b500061cbc04a83e70489025605a8a9b153a1cbc1228a9b153a02d41338003019e0e2454f85270286207c1df89fd129a304443381471a82294c64b824b085a1dc403b8094819f101c33840b5816a2a6c001826718ee01d61f285190516156c23581e500e902d60018267153e02d455080c58d16156c4a58c04816b099c54f8003153a2a6c397881f013e1254588825507ca050c2938a2f16ee05c41df8031016a1e9c5da86e5123602c458540b588a22a7c2938c970ac603ac592869f07f2013c1f1405580620efc25887710fea053452681c901de1f9a018c4b10ab214e406940138e6e1bd43c8400380262a84018894d153a207c4fe80031d6e37141338c2b0c5a33fc1e580bb153618fc3da872f12f631dc49789d5048a2e546588a9f1c2a331417d8173028629cc49c87eb1a0e31bc72988dd01e201341a5886d0cea160405a83f9060a246c02a40b59b8a33fc01e8d3d100d00c60098aa100062a741338a9b0c7e1ed4397897b18ee37040b88a9f0a56050c24a8939126e2ff446e83f9097216d448d84951542253440f89fd14c60a3440f8a5d0c4e23dc0478197087d0096138818680273a8c67f8c2b153a000c0098267153627f401880c519620f646838a731a7a033c66287eb100e18b41e58dc5193602ec6378d490cea373433b88e70b82009403681d51ca6220476f8d131a72376408481d9177a09dc12e8ae302063aaa012cc2b0c5a33fc1e58dc504ce) (ReplayFast.packedGroup 6 0xb22074ca99001a1e8c51d87db04d222e4507830705d62c3c69f84ad0d92027c2bc40d5801a298407440cb953a207c54c80b5153600e40068a6500ae2a7c065851701d20f9c06a80cf007e2aec3fe89fd129a11bc5608523133e2c9c21040d5807202d454d8a99001a2a7440f87250f4600fc55d809b13fa11bc3ca837d023e2eea011ccc507ce145c54c8a7310d61ca401180d5042605aa074ca9d103e00343d18007007e1ff404d89fd129a054206acba51511032e51d81e901d1015e6d8863916f900965328a9d103e1f9439281830f6a015c01282d10f92160c3b140c58a1a14b460940b595362a7401c80c50ab602d440f892f0dda0d6c55d83a3129e1c8c4e740b581aa00e454d8a99019e02d454e876501da032c54f8517141903b63608a6d0576363464740cb816a2a6454d80d50072033c06540d580722a7454d80b5018a156c54c8e531bb21c1469e8dc5185618b466282d30c8e08bc64d8875103e3b7c68982c301aa25046a48a9f1c2a30fc2c0800f00de03b406a8a9f0a2e2832076c00719a227f43dd8ea30a8a222c4428881196216b435a8a730c1a21ac08486111c3a2064045807108220b8206aca9d018a2a6401c8a9b0ab6033c05a80d3903e2aec00e40cf8f46190c37b84d7023e0ba2062c5550189032e31e801c818b02d454d8a9d007213fc29b80c5000e2a646be802e818b2a744fe87fd0e3213fc537881f0f46135c3dd84d900da07744728a9f0c6e10ac5dc878d02a2277a05aca9b153a00e40068a9906b603142ad881f0dda24bc55d83a3129e02d2062c0391536003454e8a9906b613fc5378537005e1a2c54e800d15321b1c38c87b30eae259c40f800d153e2a6454e835b005e28246318a990f661b1c37689c304f900be3d18c51062200ba05ec81f096502d63918d7081671abc587409b903e304201cc039003e2a742ad8cd0811720645f7407186be32fa026c819177a0132037c35f10f5013643d8bab11020aaa01cca9b003e00e40268b690e7a2a7a026c01f009a334454e404d80720fdc704403980722a7400f8a9f103e244c66889fd041201c42aa4039803e2a7401c896f009a3342032c3bf182d00e600f8a9d153633440b182351276298c03a8e5300ca0d7c714873d1c2a33fc4bd857d05f6341c615862d017631bc0bc8a73196233143f5834b001e27a46e283cb10da1eb4097858110f627f40d286b51a26147440f89e70bc23adc1df8d3d1436042470e8e310822104c44f8139184a1dec5a085350a5e3b5c0378c3f007238141c88c7d0b1603dc07a892280df33fc61587eb1a72385454e87051bb2007c2f08eb71b8a32ec308881710923ab401a86e105c60f5c4558e2b1bbe246c3b94065953a27f400f89e71536026c54d8a9d003e1ff4536899719a224ec64786c900de022c65c81790a9a25bc04f848308f20ffc54e8cd102e206e43b881c503820194159409b953e1f8c048cdf900d9022e54e881f19a2279c01f81630e5e08d416c88b9068e231c3fd865c810b209441389d317bd01d64d38c6a80732a74411872f0f6a00e46de86c909aa25fc33f815280e32a7c49e80410b31013620083ff1aae00e646380851ba500d675b85e114f9007e1338003009a2a8425284f3003e2a6c31f80390e6207945e08b1d006a246470d40398166099c54e8003009a2a8400f8075153618fc3da80390872155c15c807109d60fd44a989fd094e13cc14f83bf0ee216ac31182d90136354c1a7831d06c208e4065848511d61cac2e3407193fa1ed431f8aa109e6050c28c87d3083601c45d189390dee2e9c4a787f917b208e43648cdf12660a7c31140758006013455084f30a320eec1fa8d4280732a6c31f8aa109e6050c28c829f0122156c15c80bd07ce217c1c48b031b260b1200fc04d1542000c133809501660134550800309e6099c54e8039094e0a7c1df81bb13fa02d42ad8557003e254c1fa84eb0b561dc43118d5301360c741a7823906c2032c0b98732803f013455080b50ab6099c0018a9d016627f41df8a9b09e6129428c87d30116394c0268aa1000602cc133829f00ea00e41948e13185618b467f80bb19620f646378d3d1a920e046898005080a1604676824f050a14640a1841b016a156c76f855703763adc2538e29153630fc2528a731d461bb40b98cc5120e0ac42dc8dcf0d9e08fc44080c5003e11746a78d6f056a0c8419c408b819e241c15c804b163a190c3208b3319d6168416b808b13a9033e28c8143083627f40388ba305d6190c32080ff0b42337c4ea8bb30b8d032e2528143120e1f5466f8aef056e0b2c1c740c58b7230fc2528cb11d4633fc48182c913d22e945de832104ba10a468140b5809a024400140718286146403083d319d900e61338003009a2a8405984f3094a050c28c84a7053e02d42ab80c507ce0e2459a841b058a1dc403e82db11b200e402588df044226ec08d8070818b099c001804d154202cc54e80b50ab602f64fe87fd15360a7c03a84f3094a050c31c80bd12a60fd42d5888f04721dc403e85c713aa1214183890719de00a205ec63914da27f43fe81430a3233b412a824f005227ec183864305722e8c0a08cf880eb129454f807504a6202205ac003009a0242059c04d15422a6c54e89fd0166156c2a240b380062a6c59c8322812b0a7c5e04091954214641dd83f507e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4400d835b005d006e0088a990006002c54e8013103e00c454d8731006a0094015811f09ae006c3fe8a6d13fa0bb431e804480372a6c00980111532000c018800b1dbe30ac3168711198a0b4c05b8dc51a2608dc32387d110da19d401a80250056047c26b87b5187e3a8c5398a9d0e0a37646228ce7103e394c53689fd0f76221434e84750d6a1854402871b02fa00746e681091c2a071c70e801b0c2200e42a28cb0808b1eec26c861b11c60b1c2d087ab04fd00ae28b8a99153a207c39881dd00ae001c1f385710862108452980e2804b2a6454e80110006004c40f803115361cc43f28159004a01143d7811f09ae00ac55d89fd129a148c3dd88870a810116018801100061cc40f9402580622a6c009801115322a7440f800b0f46009408f809b13fa00fc1be87ba807334f44354025953a00440188a6500061cc44c1847515361e8c009802519062a640d5800b01aa13f401a8517103e039c1df838d03fa246c1ca803904aa038c32f8bb513de389a01ccbb7084235cc08c822d0132044c0804035953a004c668402b953a207c44489f70f75009e4f38ded13ce207c23a865d0d42246c12a81f50655004e54e881f15362a74018800b0ab6004c3d9801100061cc456387fd03ba23b42a540139532004c01a8a9b0022001c0058031153a000c4fe881f0f761cc40ee82310d3a2a640038a6d09ae00e424a83ed14da1ff43d1873105ba185415d871b0d92009c6ed802b129e2c3c573403988ea052c6c682ec806b2a6c008800702e2002c54e80310ffa2a6c008800313fa207c6a584d90d821b141e781f112962f7460b89e7015601444b6818a802723e4008803100162a6c01f846f02c61e8c507400b80160444550400b953a00c454d80030e62091400880311536000c39880130c86002a009c01100622a6c3d180030e62004a005ca99153a2a84532881f0fca072c08789fd14622e4c08f800b0f7500c60088a9b001a2a647178002803701c45de806f07ba022c00d40279532070c5aa401b83d60a6200ace2906be27a2008ca9d00061cc468a801f0022334400d8aa10ab6000c01c894b15ba030c2cd8a6f002a0cec54c817113fa0efc60185e11d6e30ac3168cff017632c41ec8c6f1a1e005c6e28dcd0cee04240ec83cb10da19d447381d51ca62ef4209889f1bb2344c5398cc50fd634e469e87051c5224ec0d2804500ea313c65586b50c2205bc5a08ed7040a00d475682f9092a050c1e38c3e8037007c00a873d1535005600f8a9f0006334400a8aa11296156c56e80c30b3629bc0f08d5707fe24ec24a88f1049632444d4826e802b2a6c00f857d003e334400a800303c200e454f894b15ba030c0f284f50ee20efc2ad8c87147e2f0c27e893d14c609bc4d48422802b3314008801f127a298c03a8039153e0d7c7148e150e0a37646e28c2b0c5a33fc1e580bb153605e41698c6f10da21d42c088791a0e334472989fd12f6069465886b514e61fac1a58d3d1436003c08489e9177a02142098c3f00ed004654e801f19a22a745bc8a9b003e000c00884fb0266007c54d8b790afa00e454d8179153e006c0b884b1077e30cc1f483790096070c023816d004e06da008c03916f22a6c00f8003077e00c40f0894b0a6e355c6438011002a28fc39e8a9e8063007c54d8179007200c41df84b116f215f44bd80b5003605c454f8c33013e301423b814306f2325c02581c3009e06dc247844b089a358a032ce2902ad011640f89e700ca38aa01cc0391a2e000a01cc01f0072334454e40399536007c54e804500722a7c3f189e713fa024201cc039153a0114001801f1296078457a80ab1352156c0a184950d4a355a028c91b0b661e9c0288b0f0369011654c80030072156c4a58495061d00e600f8a9b008a2a72015c30d0471000e0158a9b00e6000c01c8aa1001a388454c4073805600e40018a9b15421c941228a9c8057000c00f8cd11539000e01c8a9b00e6000c0158aa10e4a3452015ca99153601fc321864100e6000c006803915421c9423f88fb07aa066451b8a310d8a00345328a9d0e4a27f4183881f02b206141ba802a80ff00e45508a9b153201cc001800d0e4a1e8c009cacf15422994573801280ef0224060407380e62a7c01c8c77153501ce01c8aa1153601cc51d8dc080e700e45508a9b0e5e01cc3d98be880e701fc714835f153a1c146ec8dc5185618b403b8cb107b2191c1178cff18de21b443a8a9b02f234f46a48c4519ce21e453980730072341c7298cc50fd6201c6e6810903b22ef420980c10c2234f401c8aa114c624f403a8a9b1856021461f8da50d6a1b62039c03915422a6c39780730f662fa2039ca9b02f201fc1df8c33003601cc0b8813507d20de402382c4810b2a8429e872f05ce279c6e08085022e28b428f89770d4103062f08eb7113e38a40b78b411dae088c1ef821b0dc200d47568157016b2a8428a86f50dee24f451c81bd15fe150a03fc03915362a74022caa114c224f43ed80450469004e550885b0026077a03bca9d153600e44bd8aa080af2a744fe81dd0ffa10ca01cc057016a00e454d87a3106d015e01c80b500ae2a7454d8a99000e00343fe80cb02c600fc23789fd09ae0d8a02bc0b500722a6c0658a99001a015c54f80c5153212c40b8855b153a1c9400d807701d2388c0b18c050c260b64060807f0486) (ReplayFast.packedGroup 6 0x14641128143006e2bb401985ab1012294c06382c905ba021c2748061040207fc16284f500a6016c05480a7196a0d34531803f18ea267c3f84057818e31fa01bc03715d9010e0148389058900ee0018057077e00ec003851907da01e454d872f153a298c2ad86fb11b60e9c1cc894b02ee04ec08a847114821774364853500be05744bd804280bf02e40868ccb04221d6c3af809d0f6a2a9a02bc55b16a5011e003828b0052096201dc03b153500fe1e786fa80772a643d9872f007e00ea001c55b0005010e5f180468023010c596888b00210146031804d80f6294a023c5ef1afd00266f68a9c800f00240034041953e092c12b403b8dce2a6a016c52715b500a628c8080803f1bcc6218a988037024c0c9400b800e007a004c0091535000e00d800302222a62001c00b002603cc001401b80262de4005c2671536001c00f800500162a740148a61127a27f420589a5134e001c00f8a39008200145308a9d0026000c14e816317c227d4643803b1236006a014c00500162a6c31c8a6d000e007c0098003053a1ff44fe88c118020b540b883ed005a1ac2005ca9f000627d4009400780522a7c005800705d6004c001829d15b900a6003800300260a741758da0800f2a6c3d180071542001439283c30f21001e0038a990f461bb417e40078006004c0798a9d0026000c14e855b13fa0fb40038047153e00143fe8171092609540148a6d064e27ec183882d128d011e00989f50005009e0fc8cbf11022ef444f8c59008a012c0f683de804b127c0ca4015928632b2008c52117ca2642006ccbf1432096a005caa1000a25346348096800b2a7454d804d001a00140128aa1003e162402340059a262a6c026800d003e0094550872f14c624f4615862d19fe02ec0018013053a394c69e8e29196224d424d8a7307b231bc1c08d49000a2a6c0128c76800b2a7c70a835f073633f43f0824d00ae004402885b9187e001431287b3080a08a4662800b0eb206041588eb7002a01b45de84131c622eac5a0802700de028c032405795361ed431f804d001a007c0128aa10e5e298c49e873d00a3004c001849b126a2a7c1cd8cfd1272189400840319bb2370c0184047953627f43728046809b009455081111531011e480813d0b8d00b600980830005009e02388a500a20f7c10d804d1da609d42f08ea2804b004c01380030ab62ce401240279536099c006801f0006004c2ad829d004e0ffc2008d56804f000c253801302e2126c14e855b005a12ac0358c87153e0e5c120873d05960ed43ea81c10565008e69e801d8e1a194a009c013003e02f454e40139536004c55080710e4a0f0c4a68a61000628a454f839b17ee094c19987a3016202bc19b838e8027004c0018a9b003a2a741cd835504a6008c0138057000d009e00980031536007454e83550c82190c2d0807114da27f43fe84a50736094c011802702d220ac4ef88431775015e1ac8002804f000c60080ad004d008e00184a513fa2a6c32186410b4201c435780b30336171c46086b313be017c379896300ae02aa00ecd4515361ecc54c811f0026000c1cd80710f462b3c37a86f7003a29dc0478023153a27f46c440238046000a009ca9b002636c454f4013953601c454f80130dea0072009ca9b00e22a744fe800300e62a7c31c85a10e3228a43d180750f6627542e3829b0026365203aca9b0e321e8c38b4073953e18e435780730b8e2a72039c6af09220b1a038ca9b001a259454c406f98aa314c34881b113fa24ec0d28e0d1946357c18e8a6f155100c654e8705006100e64d6820c805f00bc35e803880db376406d404f9d460a4c14a804507ae07b4025804f09523adc5384057828623345b140558dbe0dac0fb40519db2088a027ced90581013676c86e080973b5c16040479d5a3afa022cedf041500e6356823e806b160411f403199ce21e2017c6ad10f500ae2ff8e1e804f2e9c0eb402586462a6a011c845107e199200dc25f153d004e54c829f0712025427983e70a32050c3e98771058a106c03e8427085e18240d7804b0de60b5c0d94011849a1712005c003053a2a641238da100d6154c0b8805480072a7440f80310022004c36d8a9b153e18e46d8800b00061cc40118a6d13fa007427085a100da223c36281d713be2a440a289ef0035008e0088a9b00262a7c01886db0c722a746d8800b00061cc41f6849514da27f400e84e10b4201b436281d71522051400dc459083a03f420f401380622a6c54e801100061cc4009881f1c5e2a64067801b0ffa29b44fe896705da18f408f804480372a743828dd900222a6c00d8003001638bc09688751b8a30ac31687111532331416980b7188a339c0188013019e394c0e98c3f09f6207c76f8d130046047c0128ea314e61ff44fe80d30866151470a88851962005c00786b5021201bc01c8e1d11021844038808b06a5009654e801319a1008e54e87051bb2004454d801b0006002c717812d10ea3714615862d0e222a6466282d3016e311467380310026033c72981d3187e34f42a8855709ca13dc27d881f1dbe344c3d187310e2e04844cd86e51962005c6e68109038e008c00580030036004454d87a30242266c54e80310fee13943988027128a0624474898280473a8c4fe805701a6253c0038e15172a12a40118e1d0bae184403883490099006e54e80131536)) (q (ReplayFast.packedGroup 5 0x14c7098af71b8a005c32a818100ee21b420285b914e6006475b8cb11d4634f46898731005a2a64003830719fe331401280131ca600bc55d8a9c805f227461f8daf1a72313c4d6806d005e00344408bbd18b2011415f8d4e807f207c54e403b802627bc4f68036804f29d42ec8181004d00b6012802d18ee2a6a016c02d1539006e00d8cf8805b2a6c376881f13fe3374269813f009a38044a7851900a22aec0a18013005a019c1aa800715da00dc06f80d7014220341648731113a0afa016c01300f20efc05c8a9b0dda207c4ff8cdd09a604fc02681430a32351c11280a906aa2c740c880f1046626fc0cf81a3020d008669e805680330194039800b07120f9c28c8a9b0076001c03280470a3200b454d800b044a050c53684e1008600640108087166201840ff82790e62319c107805b01722a7440f8abb007e0c1c02f82a0807f00fc0054043805a01941f38519153601bc021881f1539010e023863901d500ee29b806b00761cc402c806f153a207c1f38389001614dc28c8073007601ac3988059153a27f402382250286018c00f86090842095405c83bf06ce01240198d5500860eac054838e80b3001c112814300320084043805d03fe09e43da8a9d18ce01a402d843d039a207c4fe8cb5069a04141e783b3043a0a44223844d00b22f8c47581b680cb2a6c63b802d800e002c1128143153e0094046852700ca00b40ff806915a901be00589ef14a600dc30440658b3a002a025ceb70095015e67f85b901a1014e11e80291429010600989ef15d90096012800712ca2a62012c05300ae155c54f851700e6004c1cf823d005229fc0468225028601043988ad503fe02fc16281310066039468a80f9014a2a645f18aab163a009202bca9f00260e7c5a9405397622a7c0098a9b00e20194009805313de087c02b40538172014a032ca9b0f662fa202bc9df17e5014e54c8057153e004c12b8251011a2b5411281430a4e001c0ff806911b22a6c1cf821f0fae289c0298191083e1bcc03d89fd1539015e10f806517e5013628c8a0500f6015c02689d88007000c2ad83bf0df60ab4157806e808f000c2ad8046803f1b9400f4043800e010a01dc5350076369a039c5110007000c009404b98b2011644f8045009601cc1ef4077998a2a64003818c80eb331454c800719fe0e92039c21b007607b2013c03b004d005600a8aa0808b00ec022404f8076013a038cbe7154101be01d86e280d700ec5ed406598e22a8202fc7b50c2e1d7201fc5110172227455383c5076e1034555401f8dda007a01dc03b153a207c54d8013129a30444fe80bd1c4225ec66b89ef15321bcc57280070052) (ReplayFast.packedGroup 4 0x1d417d838118de352433a8143044a009463b8a9d1bb2003c4fe881f19a21c1475180190022220475b803f004e2ef461689e9034e28d40c38e28801b00b454c814300262bdc0128c771a7a146401680751532001c67f82fb18de35246e28e53004a31dc0098a9d1bb2003c66887051d462d4c440803f177a00342ec8a75002e0372004c02518ee34f401680751532001c67f802f05f631bc6a4801315ee371468989b714e632c46628c3f1b5e008c69c8009005a2a640038013005e2bdc6e2802518ee34f403a8cff05f631bc6a48a731a2626dc6588cc5187e36bc01186551a7208947298a9d1bb227f4668870514ea0364010801f027e00da010ca9d0e0a207c4fe8cb1005a331461f8daf1532001c0a18a7300262bdc69e8519004a00e42ec802b1c26184453f8c4f004213dc0d38a3504a2318c4ae8d40807300b454c8ea311020094009800d177a00fc1508d4e8013010c709803d0072313c0d38a3516a6038402080088073394c0128039001a2ef42098025153a0d946688bd5009d010e0668012807f00b454c8ea30032012a01dc9ef13ce294c0648808805f006c0af8ba702ca1b9433d401b804a31dc0168307007e018c4f682fb00ea2a640038cff18de004c4f3803b0a32050c020803313de00a440485ab14a6031c112801b1a1e))) (q (q (ReplayFast.packedGroup 3 0x18e47148758801f003c31c8e28801f00c41af8e13007a00d2006c02d153229cc004801b1a7a057c5d38d1302ca001c67f8cc5113a30fc02a89b7001a003c00e400d804a003431c8e28801f36bc6588b0f0b6d00360168a99000e33fc69e8075198a30fc02a838118de3524202803106be384c01a81808013004c05c801b004a31dc0168a99000e14640af8ba702ca004c01782250286002430b889d0f6a007c0e6800d1c2602341cf81ff18ce08541288334801b004c0168a99000e089400f802518ee14640a186170f6a07343c28d4f0de634f467f82fb1a2626dc0398e53001a155c0168a99000e004c57b8dc519fe) (ReplayFast.packedGroup 2 0x1e63b80248003009463b8009104a253c000802d1532001c0098a9d13fa277c4f680410a3200cc55f81430052356c0308b1d0b5600ea004c0090036009463b8d3d005a2a640038d1319fe01d4009800d0dca219417d8dc518de0e046a48675001e2a640038cff05f626dc0128013185a005c13d8a7f1c26)) (q (ReplayFast.packedGroup 1 0x2a6c0008003017237aa001ca9d153600140018009001627f400740018002001a007c001002900360008c76801300041e14003899e000654d80030001) (ReplayFast.packedGroup 0 0x153600040068a9e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088004002000008000002000000000000020088440000460200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088004002000008000002000000000000020088440000460200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088004002000008000002000000000000020088440000460200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 54, 58, 78, 82, 87, 91, 101, 157, 183, 205, 218, 231, 235, 250] 0x400088004002000008000002000000000000020088440000460200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
