import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1161ed)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1d239434865)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e234467891)) (.fork (leaf 0xf21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5a034)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043f87d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235469855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x105147) (leaf 0x1322240c809)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce38c63867)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda19426845)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b44682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c169) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0xee1bc34867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744681d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb255d2b8)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c336)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xd219431845) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac568ab)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xca58d240)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021f43a85d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xba56d236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a859)) (.fork (leaf 0x10616f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c6989b)) (.fork (leaf 0xea1cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b45288d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1101d1)) (.fork (leaf 0x1d21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f841) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2844e89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x122894)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc8589310)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a859)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x124898)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4d82302)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4561234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x123896)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x1111a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbd5732e4)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842e851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1d439833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45588d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21e434865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f871) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c63857)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcf597242)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x109147) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758730c)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202304588a1)) (.fork (leaf 0xce19431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b435863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb355f2bc)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63ac5d8ab)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d452825) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x108159) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32849) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238460881)) (.fork (leaf 0x13e25c4781f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbc5712e0)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x10a16f) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12581a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x118a2f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61dc39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae354698c3)) (.fork (leaf 0x107169) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x202384688a1)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb155b2b4)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd159b244)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15626c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120890)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd85a9248)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10f1d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c63867)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be344678c7)) (.fork (leaf 0xee1bc33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb5563234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1171a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x11218d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c234467891)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da39452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d80a)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c436851) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61dc3a873) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1e234467851)) (.fork (leaf 0xf21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x6604c)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbfd782ee)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1be36c6b8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x107147) (leaf 0x15222414809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee39c63867)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc758723e)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce19c31847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0xce19431843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2c45682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0xde1a433847) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd259d338)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1181c5)) (.fork (leaf 0xd219431825) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de3ac578ab)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239462865)) (.fork (leaf 0x1021f42e83d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbbd702de)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842c821) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x20220438861) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x1422744d81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846c8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb0d5a2b2)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de39c578a7)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x120810)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023f4768bd)) (.fork (leaf 0x17e2844f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3a472865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd7da8248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c631461883)) (.fork (leaf 0xd619431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f80e)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1a433827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb4d62234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd45a1246)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1161a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3785f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xbdd742e6)) (leaf 0x1ea2f45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437831) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842e821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61d439853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744d895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728e3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a473869)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122814)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107151) (leaf 0x1ea3945a8a5)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc7d8830e)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2744681d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11a804)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123816)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbcd722e2)) (leaf 0x16a2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1151d9)) (.fork (leaf 0x1021c437869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12589a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c32863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x10a169) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2844e88d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c63897)) (.fork (leaf 0xe21bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15229c52889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1111c5)) (.fork (leaf 0xea1a432863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1622bc568ab)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc9d8c240)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4781f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a472865)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb9d6c236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646a899)) (.fork (leaf 0x10116f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625449883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd8daa248)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431823) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x12222408809)) (.fork (leaf 0x15629451883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc658523e)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be33c6388f)) (.fork (leaf 0xde19c31847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5d64234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x132834))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10815d) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea19422825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b43284d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11518d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1c234467851)) (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5602c)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ca31452865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x11d88a)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c434831) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1121ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32022c5c40b18fd16262058c7c8b0f102c63d4585881631e2216c42d18e5160e2168c708b0310b4637457d885a31b22bdc42d18d510be2178c548af310bc6294577885e31422b9c42f189d15c62178c4c8ad7002c622456989062fc22aac48317dd154e2418bec8aa3120c5f5454f886e2f3a22ec45d177d152e22e8bbc88bf117c5d8449188be2eba218cba1092210c45c9451189222e3a286ca79105913fe53c86b689fb29e42dd429f94f60a7a0b0ca7b02c1020653b808080ab29ec02a4285850a2a1a27dc843134913e604b84f787ea040a26dc74716221d12262c33f077d130e3608744894b0f9c2ff88930be912866be88451afd125e6af80011ac1009e08180270211118e03b807080872a0c16f804305cd110650689ae887b2f1c5e484358c122a02217cc4907e6312a216cc670d9a31a2211cc57159631620c0cc83190a0602205cc75080231da078cc3518662b1460540e981d2307a005c00b185e307c0ec800b08f6120c61780f117c22fc4601800b090610dc61780f11862305c60c8c0b17fe2fbc24b8bde83b32fd45618bf681e3307c5eb8ab717b1002e25080f109062fcc23d8be508c62f5422e8bc503b2108c216842f086a102c0058f211e3e2d52005c00b16c5102e2058b70886b10f45bd442f886a2e22216c42f1731108e2118ba883b311045db40f1890611ec21b845d08be301c6048bf517ee2fc45f08be317ae2f445df8bb101e210c42168b9117262e345c081d916fd03c65d080f117351286241847b086e306c60e8c0b092a300c5f88be3092f2f3c5e38ab3179112566058bf5157e2fda248c49116fa0f8c5bf4491885a2e02241cbe707fe2fa223dc43708c62f4a21bc47b090610dc218842d17462e945ce8b9117262e345c081d716fd120e22f8bb288f711745e0446388c6117c2208bb488c711745e1445f9756000c5d6445d97720f9c5dd4441884610dc5d34423885e108c5cb442f886a10bc5c34435887a10d45bc443d887a110478f8f1d16a511060058b60887b102c5b74437884610c45ca4423885e108c5c2442f886a10bc5bb4435886a10dc78e8f1b16a110de0058b5e886b102c5b64431884610b45c14423885e108c5ba442f885e10c478d8f19169d10c60058b5c885f102c5b5442d88462dcc216842f1e2e3c545a5442f80162d62216c40b16cd108e211842d1e323c5c5a6442d80162d6a211cb69081729ec5b2400b94ee2d5a004c0091612002a204c009160e002a203c009160a002a202c0091606002a201c00915ee002a003c00915ba002a002c005154a001a200c0051546001a1ffc0051542001a001c005153e001a000c001153a000a1f9c0011536000a1f3c0011532000a1f1c001152e000a1e9ca7d14f22a421e4ca7b14ee2a3a1e0ca7914fa2a321dfca7714f62a2a1d4ca6f00150e8e535800a870729a4005438194ca002a1beca6300150dce527800a86e3293400543639456002a1b0ca2900150d7e513800a86bb2894005435b9446002a1abca2100150d5650f800a869f2534005434d9296002a199c94700150c6642c80068617215c003430990aa001a179c853000d0bc6428800685d7213c00342db909a001a16cc84b000d0b4e424800685a3211c00342b79042000a15ac81f00050ace40e80028563206c00142af9032000a156c6e1000d0aae36f800685531b7400342a78db6001a14dc6d9000d0a3e36b800685171b5400342838da6001a13fc6d1000d09ee367800684f31a84001426f8d3e000a135c69d000509a6312800684cf188c00342658c42001a130c61d000d097e30d800684bb1864003425b8c2e001a12cc5f30005095e2f8800284a317a4003424b8bce001a121c5e5000d08de2f180068413178400342078bbe001a102c5dd000d07f62ed800683e7176400341dd8bae001a0edc5a9000507662d3800283af169400141cb800e168c00241c1800e1684002419d800e167c0024197800e1674002418f800e166c002418d800e166400241878006165c000417780061654000416f8006164c000416d80061644000416b8006163c00041698006163400041678012162c00541658012161c005415f80121614005415b8012160400541578afa00220a9c57b001105462bc8008829f15dc004414d8aa200220a5c54f0011050627f8008827b13ec004413b89f2002209cc4f7001104de2058008826b10240044133880e0022096c405001104ae20180088247100400440ff87fe002207cc2b7000903d615a800481df0acc00240ed85620012075c2af00090396156800481bf0aac00240dd8552001206dc2670001034e13080088153097c00440a784b60022052c2590011028e0b78004814305b4002409f82d6001204ec1690009026e0b38004812b0594002408f827a000203cc139000101b6099800080d702a40024069814e0012033c0a500090196051800480c702840024061813e001202fc09d0009017604d800480b701b4002405180d60012024c0690009010e0338004807b0194002403580c60012017c061000900a602f8004804f0174002402580b60012011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xdb61b68a84881b100c20646e388021b8a3c3c3e700e10b7e16f8a828eef0f8c01542dd85ba2a0a15cc005057111362268a868887110c543444988922a1a223c447150d112e2258a868a031014280406f800601ba351c3f30d45098e00382628aff0b9c54142e585ca2a0a170c2e1150515de2048a6c8013002453845538f0e2a0228dc51b1511117e1f385f484f700242bf426b950e052413d826b09fd07661f987770d8a1a8a05ac577016a30f40788c33186a30fc3438c1f1846303c22f8bf501922fda05ac7df0aa6307c0ec87df016a117c6088bf90aa21d1c21e854b09221e042888b8b15522e320eccc0b181e076422f40b597ea02d45fb47ed848a08aa05fc0c5017e0efa3f5c7e70c0e19823f4ccb70ea632e220dc41b077d157e004855f0afd130e3a584c28fcb239c4778a948f031e045cf45538aa6309a3b4c7691dcd1f8e3b48ee48fbf154c614443d887a2f2a3a3c74717b51f76541803900b60b823edca810c0a1f5654087c50f150d6e50289eb06b621ba265c4dd09962a4a3e9cdcd062a373a3e8cd090f92342a3e6ca810f861aac3c747b19c3e237c71040eb95060b7c07582e08f5b1d840f583d30f5700141e447a79a8a093c6a147a59a2e342456d8d0a8f0b23a454a46f38b32140c1c542e385c62a0a377ca8305ce2a9c171464785020d922d7c8db11ae2a5223aca8704fa11d4224456b950e0a0429784448aab1bbc37983c08a9f08c4110449584620884241c20103fe0efa23dc6cb0e7910de543841709561112217c3e30b5d10b637e86f707810e261c48e0a88471b0c3e187b68817224c44883c0873b041c55a810c87330e741cc8a9281d324545a089108017108c3c2840b085a1174632842f0aaa153c005843708f6120c6228c33188e2fd424a80e917ee30d43238bc881d32f3c5f180e917ea30cc0718bd681d32fc45ef8bef180a305c0748c2a8a9f153c5ff856b01e2304a2aac56b01e2155460b8c2d0016311a3c2c181191d108e6518ca10f0a108c649478588ba31842c1858b0af30604646445d8af21e142a98c2d08ba155460c47859886154c6138c1f188230d45638c328aa7117460a8c13092a117e2188bfa88bb10c42a78c008863154c3c287a508ba117c3c084308f4b10f45e647858e8e2f723c0cb9b0baa2e723becd51000e354a3bccd8b000a36323bace5b07f239623b5ca871d8612fc762476995123b8c2988ee08ecf3c0c2048f048ad33c2c0048f0c8aab153c60285690e8e11ec5f0454f8aaa1d9c21e854e8ecf1d1c5ef4765950e103c2ef474797ae02645ec4731986630d434b869107a51cae6e38ddb1bba37346e78dc115da36e2394c3d30e4f0ffc1e442cf85220b3c13647258d821d0a391c5310a451c7600082c30e391c864408a948e3f21a443985c90e120f4c43c8a948e1321dc384471d84ee09b2386c9c9135d1c2e754847f1d551c2643e83d28c5718ac2da85ae8c5318a431583c086430c8454145dd8bba0f02382ca81050609ec3c442a9950209441e9828f05521e2213fc74104fe09441e94703915a2a12380c785150109fe39e827f0e811bc6191831b07911bb640186c50e791b9e70f8e210caa23c454243838fee0e0c2f344c586761312298c531150d147e28f8a8881bf0e2c06f83908dc305fc25881aa8dbf09ec147873e8dbb1a041e946db95060b9c0218a87089a111407a80a10791037606e83c88db30f3449286628daf11d423b83c8885702dc05c83be885310ac21483be8dab22bc54246d38d1e2a52368c8ed11e60f4a367c91716422462363c95f13c11ade47688e911e60f4c3ad8a94897f12fc54146b5950e11dc0a384488d672a1c23b814708951ac65418a8505e222bc142850c8d5f09240b985d68d5b1c4c0d68acd034d1aa62848507043d030604980c10211186619686188d4324c449d8a948d3f1a6434d8a948d3b26f44e18a948d1725744ad83c08d1332f4669402d805a2a0a33dc8b7150919e620886208ce31214549466d93522cf44d6466b8d8e2692333ced1080a3b4a32ccad70441195e20b85228cab387c1d08e208ca73aa475589c913960f4a328c803100e041a327c411150d1916196851e8c8737c470346419cce100c73446239dda188a31bc249020d18ce57885208c63105c28d4625907e0ac44d542a389e60a8a2f9c5f31ded188e2f98ef486d70dac54246218a5e148a101c2031502187e3e187bc8c3b1014549461b8c5217d230cc52f0a390dae1b48ae306d5185e3a687448c133aa423c8eaa8bef21cc58888708be73bc42038ef28be318d432e45ef83f2087a2f6c62f127a2452132c26505360f4a2f4c73d165e1cfa2f3c65d1636196a2f2c26707a516a62d48a848bc7147454445e185820aec1df45df950e111422680a108ea0f222d2c2cb0b491776363873c8bb70fcc35386ef0d4517661f982030d921a8a2ebc22915b2088a1cdc39f07360f222e0c1d303da1cfa2ddc56303fe064410f45b3925e24dc54a45a791b2169a2d6c34706920efa2d5ca3d1076270c4d345a985e222cc2d3c8dd07a5169616283be8b471d1c59587408b43044408983c88b3f28ec290459d8a8a14622cdc5190b330d0c1a083be85e32a1445782f11165165e19c8337077d16567898f22892f125c6b54593892e35a22c8c4971acd163e24b8d648b1b125c6b1440b8816) (ReplayFast.packedGroup 6 0x253e0d58ac903612536306867f0cf91be650a847a8deb1be437a83c082f705ec1df494b87da02cc1e1427f90d221b4169827e8533200409f829910d1252637d8a1313c10b861708ae105c9251e301867f0cc1187e361861e928b2a14302878b04d21fd24a1c60d0f8a1ef459687b88837106420d493384ea200247bc297100119e633c8a8891d7051c0d748e7839a07441cd415982b21f7a213c427084a0efa472c1cd03a20f22471c0c707da0f0a42aca83050212f416f45358a6a2a1a16bc03903a206b216ac2d505ae0efa15bca83124a0f6454242b3856e0acc4d24285850a2a0a426ce2d1c5e19547098df51bfd212e7448e9a8b0f39ec72785869093389471c48478b1a3852418cdfb1c2920be6fd8e0e905b374c6f4482b892236f2414cda91b791df66d48dc28ef31df43bc48239a1e348a406cd0f1a511eb635c8cf88f4f339467c478199ca33fa2c2c58519a506060c08cae8eeb325c657476b830232a23b4cc9719511d9e3b48767109a39f23b4c7751d151d9e3b38587109639423b3c747109238ea3a3c721108e389a390c58d105a38422c6c58d105637f22c6c551105237aa2a8c4a110463752250c4910f4e36fa248c4a1092215442c68d74894312846d544918e3e12443c08d3a8e3f1c7c3b58d248e3f1af43b38d108d7b1ae43a38cfa8d731ae43908ce68d73161438f8cd48b0b15ec2c28cbe8af706042bd8caa88c70f9c009859708c506062b88181193100ae007800d07c601342f0802a8ccf0c8c43d888506361ca22e4c75903c61eb22dfc80d0d7915be4a188f68adb250c2df454d928620c2279ca4b105d0ff652586b8854b0ff4152408587fa021202cc3fd00b11236279848c864f13cc193405789e6015a150c54d0541058e2a68162826315bc09841f18ada07c2218c43110a90b9e2188c2305ce199c61d4571886215c42e48c248b27164c3b4485190a21da2470cea71d6d233e7528eb691973a9c75a48c59d4a3ad245ece831d2d22e67418e94916f39142c748b59c3a38ca459ce1b1c6522c670e8e30915f386c71848ad9be2382244ecdf31c0d226e6e48dde911f372c6ef48899b963782443c5811b69125e697849690fb34c424b48719a0e346a435cd051a3521966838d1c90b7336c678485999ba33ca005c00b1995215e0058cc890ab308c2b8443190aa10c45fe485597f230422b4cefb0ad1162e77c85688b073bec77f45799df23bfa05ac0b51965117605a8cb0801702d40058cb4887b10f464d40b590aa15e42c58583016a11746314855887a327a429c43d193915a677e85688be73bbc2f947699dba1da23f1cedb0fc5164e760859290a33afc2c945919d7a1642427cebb0b211dd64268e788b1f395c2c745899caa1622320ce530c821dd473046418c8239ba426c84b109a39343ba8e5c909b1904735484b9c6e212671188479c1a20b66fc882b9bce20a66e888239b761e9e2508da68b0335ec2c0457d9af215f22b9cd770ae51de66b98550894316343d387791ae212846c047798ef2363a3d3cd991b35125e6a084968a9734fc2a545119a7a14423becd39092116363c0858d0efa34dc3d38d468efb1df46aa47819a421dae686876799ee1d1e671872199a21c7e65d8585994e15ee0c08c948ae330e417341818cce06042c2857b18b630dc2b841818302321a333cc210b932fe4606426d971a09b22cacb8b04d915a62ca85690ece3c222b4c5691e2116562ca85c90ece3c1a2e4c5691e1d164e2c98ecf0ed63b222c9c6671dad16462c88ecd0ed63b1a2c8c6671da9163e2c787751cc9163e3208e728b1316243ba8e628b13190473845878b0e1dd472f45878c8239b22c0c5810b0e12846c445878ef2365a2c0cd991b4515f62be85810942361a2c0c7791b2915f66cc8da08ae715cc2be84a11b0915f63bc8d928ae736646cf45518aa215cc2508d828ae71de46c845519b32367224bc4970aa21e9c6a745518efa35722a5c5930a961e9c6a6454b8efa356a288c5910a221e9c6a545118efa3562248c58f09221e9c6a444918efa355a21ec43d0b1202d462f8580887b060464542e785ce161c2be857318b90b9e0c08c8884db15443a3843d0a961244288878081bb1f043e287c70f861c7c41c83d30b9221b438487208087000454182e70086037413646b791e21ada2cdca890a82166a3c2ca890a8a166a392ce1f1c421b9c3c2470d90721c3232bc001107e208a2fcc17f0a9d17d61f385f90be90b3e3a58724827f0004167409187e610540a2813e80e30f9c056809100e11866544852f0cad148e544832d0a5e186456c8522904f1864544462b87c618aa410c00104ee104c136481f8806239c4a7404f8096013c509873c8c370f9c30d420383f2080a3c7c9f11406279a220c297053211021a2ca89068a16723c6c395156a0e3a2bac65f162a19922adc913163e2462257ca810f1e2c5c3c6440987961024257855b0ae91476544852315b21472055c3ff015514862908a888a331464544481d8a462a223c5c78b15011e263c48a8090371e3c5404817800e205a1b2c365150920660008822902b10145164813880e294a408c00510b5203e20485748c4f0ffc313480b916a2a12403c8b11509058636681609003000413647f591662a122f5c0030bd511162228a868fbf0fcc09f436786ce2a121b4c3691509))) (q (q (ReplayFast.packedGroup 6 0x64c00682cb00622b8a574c03105bd1e9668c87a519ea33f255ec227157a087a572c0c30eed2b8e1df842b0eed1ba62e886e90b6a10ba3e7c7cb0f9e0f4a56fc92312252b7605e8aac8ce33aa4755870b0ce12b5e68487d71a152b4611881aa8c8f0adc4918a830c8e2a120f4c1e503d22a4a556c0930f0d1f7624383c913922ab2075c0eb0fba0f22567ce2d1d6239047508589159b1f647484acb856e19721b4cadf06d12b1e30183d29577040c55d8104958b21143c64ac387222b941c74abf935e2cac4d44ab9812e0e4255bc6ab07a52ace2588ab2956b000c1d583c8956700ec0d44ab191da0f4a556c00307a51b6e5418a8705021b6a554c84110312a9e07c844c954b093c3dd4aa3809200d40d64aa1829206b223bc14708ee113a54fc10700be040a0a4c149150d2a7654b802701be0f2254dcdb91bb22a666d28828952f0444263c08d021112a625484c68b3b2a240fc859c952332dc65c81e303d60f22547c3f5012e0e2a36ec67f0db92a360d4809f0355298608a81171525295e07c83c88c632a242978630940b00cc0be81a8854710041e9405780ae0a8c02a8011053d165654385951409285e2ca8a5714c237746f78dd7142d26262ca8a5714c226224c1c59513051d9e52b8a6114b609b44ce87671d3522de52b88b68b0f298452b85869517296c5308a5704da26743b38e9e8c83295c320485394b6214a3bcc99d0ef1124652d899d04da12446e14573933a15ca2bec99d0af9221e4ce888688bb296c22e443d94b610f20c0c26d14b6060205aca5b01691636136899d14b6163470744a194b6267413684a0905709b452d899d10551eb652d826d0f591af652d826d0d791c86136899d14b61c822a8c26d14b626742a88de88ed709b452d876a8e3f296c136871e8b0b296c13685848af7296c136857a8ae3296c136857081e3296c13680f08d73296c13686b919fd216e005885a90b3002c42c484794b62674136884690a3165442845938b2a164a2c8c5950b21213e2ca884e917b298445e48b994c222e22c4ca570b11163e52b8e470b1d29fe5308e7e8fb329847404189852e0e2a01ec1a9007a06ba0c2c18503120efa0c8c19103260efa3ebc7d90fae0f4a53ec3f50212041c049804d077d29ee535840d152524ae495857681db0e9407683c894f337343338dce945f248c51743ad8ba6285443443a5874a0eb45494a7585860b241df4a7382f2153a538cc350d0e30ca4fcca851bee19544fc4a6f848a02c41124a6d924618e44894a6b861e0c445494a69926a246a533c03b097a06ca532c5951d4627ec4708593109e294e2f987e30c46294a531c7b5166e1eca3b9c77315010d561aa83611359215e1b086b68017296c42b800b194a27c2005c45d0015298673a895f1ced296e5438c5718b205222caca131d9509b65418595007e09b252bce4b07b23922529cf010ad118fe31f861108bd294605882491375293e0bf8a4d89a6129a515c93d1455292e3f48c9294931afc3ac874491d723cc38146799512150433c41cd839a23aa1f0c3e1078525fe058897e947b20d440c4a21944226b21f4c29d07d20e524c0ca591301176e1e0868b0d92176a51dca1310d128e634082370cc5197e589865e946f1a0c3428a9494672a141428a2f8c0e1b5233dcb150cf528b618482eb100d28ae50985d3085a09fa514c4d5094d186e308861a944f210c4d84a0394060d7c4d74a259426174c4344a238ff2088c0b9429b8aa60a6c3c5496f95021fc44b7492d852620021ecc92d07b22a0a496c92d1509259e01987768e0b2a043828966933f092c11b865a811302244cf4a2185b6269250fc23102fe088a50bcded1313381470b898880e301dc0384a078e960f4a502cea311c2260c4fdceb11d66182474c8e9c904b209440c47cb9a121f2c6854533897214cc40749f99bfe10c67098e2885cf2a043c48b230f1503c621880f105cd27d61af8a9493e736b46e0436b950a01ec1cf836a93e332dc0ea8cb893df387c1d88e2093db1b044d682ab0e89278e7468e9c93af025c08149d58af2162a0fec47b0d9607f24e9ccb70ec232e24e7cce119d1096e12d87bc8f9f34243e78d0a8da3387c3688e2084b7098412d87f483ef07d40fb83be939b08fc11149c390da2cec43749bd8d4e0f024ddc23102e6088a239ccb70eb232e2238c47308e126e63658a0f08f607f60fe8744931322d442688b71c8222e42c489888f8f1f043e349b78e96284c39f49518f8625424dac4df04f526ce12481028f8f1f1c54a49a39c2e38b24cfc0730f0d26766b682851add2666124818b043d0a5614a88008bdf09142f7498d82722a4a41bc83710e5262e507847a931323147408983130f3a447508eb0930b210c50688729307214442785f30fc615e4311858a93032844004447188e22a4a4bfc2310d5d25a60fc89691632080a4bec7c507a525ee3e286268dcb1b9437483c092f333a467e497792e62cec4bac5cb142621ba4b9c5cb142621b24b8c5ff08bd25be355855292db17ec22f496b843e2b3411249698d7e259e3e187ba92cb0ab414587ba898f131c25349638c0e1fc432e49618dfe153a117c22f04760892101c6bf040525663658615148a1eca29aca3b0a6a2a124abc88310fe2a524aac67f0c0219824a9ca83096200ec16f49518d861eea1b8c3711529) (ReplayFast.packedGroup 6 0x2fbe01f865c8dd318e43744bed942a20e42e8886e97d714bc140841708992fa65f38a9116462aba55fc245018e25aa18cc2d906322afa44bc147035903ce1e088971031038e5f380f301c6307c619857a8ae315c45f3cbf501922fda5f2c2d105e62afa322c5450c892f8e49e887497c329fc6e2425784ae10b2538caf90a3d201e54287031682201a2b8c57101e229c460f4bdf9512158c3b98b1f0c622a14540876f081525663b98b5880a3199c2fb403590062562017c03500a20b8a012c02f004a0b8a5eec6630cc22c2c01f87f903512b6e1e28ada85470eac47682a285db2a0c140885505da0b725edc14916092f666e686f11b9d2b5e6ed872b1b9a373c5d78dad10f62b5c5ebc5111a26349a5eacdcd00931f746e74029807206ac024802902092f4e5928e8c95df0e2c577838c97a300cc1df4bcf85fe0bdc1714bcd8efa29ba4d8c6cb13610c8e6e683231b9d2df63ea8b7c979705142224bc98baa01344374bc786ca019c1b6415d82ba0242320c8bd0c82296c4ce826d0e8e38fa288c8bd0a211de645e87788a9722f42a5487d917a21f224bc8bd092d128645e84a0905722f44154551917a15425e2ca870a5e104422647b98c5e1ee2151c2a307910466058811902110cae1958bc38512200204dc09b012a06ba5e0cb690b2a3a3474340c5818a012c3bb452d8a5a203a5dfc5990bc52ef640186cb0c1a298a5ddc84505220eb25dcc09716252c1e5098b06976f0e54030838a85ab13141df82d511ed0ca61e383290785261e6d68dc70e5622246f7889d1c0622bc70b88b71c5a23145ab898713052ed63538aa0830f061c0b785d316e9273e68b87a50fa2273a5d9c2230cb22a925d8c4bf12be11125a2c5cb16891f5e3eb8a80975f37344428dce975b17444344bab88ae3a623dfc8030d961efa425ceaf1d0e212a5d4cea91d56272c5c94ba7829211125d2c7f90cb91d062e5874f0e812b1e5638a848b671d343a885b297472a1c21b84ab014302842264ac7958e16a25d0c7f90aa504362e6862a8117022c0864b9f8d561f0c3a586e2973b1b243514b9b848a25aa5ccc4bf150d2e5e5448b1b150214d42978a2e903f1a3c40f4b958d1a1a4c32948bd9a6a1fe469940b5917a02d456a8cac816b02d46624ad5996e32e456a8ca4866337946f18331112a2a125c9cea90cf63aaa5c8c63509492e3e54184ab04ee0b7a5c6c1d3039e2a4a22fc5fd08bd2cc64f58b3113c12e2e2418b330fbd2e2666087e9170f324c3ba8cc1198627c465287688cb319641114925950a24943fa4adf88162b7a5c2c32d163e2b7c5424b83900a24ec5c0ca4100112dfe3ed8b7d85360f4a5bdca470a8226925bcc32d07320e4a5bbc00109062a225bac42d0e792dce2e9862a96e338a471587b11c1620ba5b7ca0f140e1bac3a44b6d8d96283c4d248b9917210ba2aac16d0aa92dae133865a95b70f2c549462b900611ea2aac5550c5529be6eb87d3153522e601f8a8290e30884560822690cb21c44328d091a16340456d8cf48fb32ccc297851c875307e4537437187520dc22c7c58f0fb115ce2c788b88a2314442b9445d88ba331245ec0b5198d1f663ec88bc96d31f6474945818c82389471f457d8afa26742c08db696cf15f46d94a7f8afa36c2320c64114fd16267218588969b032c5a6475b8caa2a14368875f0eb61c923fcc7f91501109e00a842690af0aac42b49698ee625a24a2c94515012cee158883f0c4a2cb44d74af596762a02511c7e7144529de3f387f902fa088a4b0c6fb12c11886544895f0c422a1a231c00d08c505ae0c3816a945b109457a47dd90f61bc444282a28cf712243ee453385d62a14184867b1459104e1ea85328677104c19d82970e390b861708a828a63159c298851e80fb10d453b807c810310d4040450d850a143203fc43514ee01fa3bac8530ee92d96045810896c71fbc3304b61849e091453144b982162b0408244b3897212cc5494b5f84022a225aec13b15252d6e10383d296b32a242b1851a8d9f10a4400463d922e1b3c31e822296af39042c44b558ba61cf25a9c95f0a352d460ee8662884f109c4964b4f849e0924509842d0ba209fa5a6c0cd077d2d2e51083d2968f29ac2bf4b458e9e1d0a59fca350aed2cf641d89b907a52ce659c81d896771a943e1881a967305242224b378ace15944884b3582d60f02599c41d083e0efa582ca81160a154a597c3f1078505ae0b7816b0ede176a595c0bd01860efa45bc8b711712c86590832115252abe2bd85850d1227c4652410d82122abc0864b279c522c9653f8e3d0c812c2e3308b0b0cc5281e3a78a06964730d408f8c32864337341908dce9643373c6e6831f15052bb66e68aed1b9d2126424858686f70dec7054b1f912a0cb45424b1b9512146c5798520962f24f42e9886c906f24d441b47b9927a248c48d41b183622aac0d747b78f722ca43db45358a6a2a024f4c6f7141e25744f4496d8ee2184c4b64b158c7a2fdc0788c1f14e202c460585709627091408444fb941a13ea57bc6350bf61dc457b4b1182f205f41df4b09941e2c1e21689e0960b2cdc3804b039c3e27bc580c0ef07912bfe67a87d119fa344a4c3c7d9130d239654f88e49223246458e8910945f28bc5424afb95021fc43e64897912e22641e04af79132184c22f4af5866e09d415d892c95e3)) (q (ReplayFast.packedGroup 6 0x2a043fc88950a6a14bc30386610cba2e9c17882650aa515be24c8493093a126c42f856f189a127c24d887090bf248c0648a830932124c24e849b0f62217c3fc823304622a04303865d007e0dca42fc49b189a127c438434d8fc6188a0a6c773189a127c24d814d045a21c20a6c14d1502181c0a4877315121264249849d0936217c3fc81a104660b7c171812d02760d3454981510b3e2c1242fcc4d0ee6127c24d88708b7325ac1108157014a15be0d08233069a0dce16f82e3025a2d721a6ca890a4e14840a5844c829b2a2424d87730932053458d852b0a5e124c6268a81061e181c541849d093e2874491834d12462a2424d877309322c6c295852f09261ec4540830f0c0e2a0c24e849f143a03241b987f9045a08c4330865d040e00fc16f82e3077604b409d8a9309b213440a88a71112a2e1449282f1122e277c4ed826707a60a0c360885f0e860b3c620437389361dcc626849f10e10d362a7896b0442055c05287f9069a1dcc24f849b04421fe44b580a502ae153c5448499163614ac29784930f622a0c24e8a1d02762a4c09682df007e00cc32e865b0c6a18e43b78bdf07820bc43fa86d5055e099c1588885181e11241e98a71050616e42cc434d85c615fc01f8033187a069432d86350c721dbc5828bdf0782249417886d5055e099c1a682b1181e11244c68a71025616643ef86cd08aa2694141837309fe23d42b786ba8b73115404841b394ce06bc0d985b912c505362498499061e05323d8ca890a4e113c0a585208a77135c53544a19512149c29d85208923149c2958a92861f14d4222414d9116248c3d88cdf10b6126c2498499189a2a0430387731b4a2a0c76c8a891a3e127424f8a1d029a277c18789230c0e2a0c5448c29121e031c4b5822102ae02943fc8c51155e1972187ce35061e222c49180c9126a245a187c54f12d60884605824f02ae02943fc82330ae2214c05a8c5919da219424b88871782307c4cc85ef194a33d465687d1160a1dbc3b88d011712345c62b8d2b19d2152c57f8a7f1a4e14446d68dc70e5622244ca88ad149218e448183c1061e0b8c2bf819b034a0d2c4928cb7192637d446e8e0311623a1c224898d116e2eac0998c33094230942488dd918b637fc70c88311c5a38a45ab8b25159a3a3475089fb1d3a23842c985f313aa188c3f185911d5a07f43294a499116248c5418bdd0cba081c01f871705be06b41a58a4905e22b1a0a6c88b029a24d4488430f8932124c50e8be70932124c187898c97cf20f4439831f13192f063178939122d053624d84930932313454087731506127424f8a1d018e25ac1108157014a08cc3b78771089205344c6813915b615fc535831f138624d41e0883d0bed2abe01f813b05be0ee456d85270a35296e0d48ab317dd267602c8987820a01562ea8054917b30145f44331866230544c34747982a2f02320cc0517ce2aba2c3c331180a2f9c320426d86622f9c60288bd0b0e26741368a5b0e8e38e22cacc150b29299660a8a64942f0cc460a8a16931330544c44983982a260a3b3c33117ce301445e876695170cc46028be7117a2a2a416c331105912466028be7117a1242456c3311159190e198864283032f9c0c0458d86622f9c60288bd0b1912865f38c05094120ae5f38c0510551eb65f38c050f591af65f38c050d791c861988c0517ce22f4390455197ce0cc460285508ed72f9c3b5471f97ce301438f458597ce30142c2457b97ce15ea078cbe701e11a2660286888d7330145f386b890b7301442d400b980a002c66d8cf2908f0cc46028be7117a211a2f9cc150be5188e60a862298b70cc46f64c59980a336262bcc0519ad26561988dee81eb03d41e4848b07fe26544e589c9110a0f4a62aca8315b60b7c01f89230cb930f65418c3d0afd314e2bf83d918a32a0c6148bef05c5313e34586c913493136540876d0fce297431d86fb0ffe1f82625ca890a4e14e440e434b869618c2624c52f066a1142623c99f0b4e0f4c175880a988b17544b34451889a114440e404180821dda621c99f12e931063ac81ac987f0bc46064c3d87b22fba5a3cadb168d30ee01982de92fb1f0c4be4c39806600aa3cfc79f16d930de1ec82de986305143ef4c2f948a2db25d3c78b095e14d45d340c580660312616c92305e130ae0a4855282ab05543ef42838d820a0c4d582a70e01221617b888512e929a64918a5d0c7629a2156ca5d0c761f82141c283055a26aa028c93500a12636224898d029b11140a6844898532a0c1e68952984f2a1c5448527103a052c2264c25980a0cc45f384a1105a305c2a84a53982a164c5294c23927a2452610c03b183b051460dc4bd0351306654184bd05b9305e5768db8982b3ba45238eea90b3301466c88589827340c3d24c1194e2303e2a08a4716d909961038264937b16d44de4c0d8aa609943c54c0983ae2a0c45c84bd05c505660a28158980f2a1444589230fe930166668773199d300e544852f066a146a600ca89067a2f4e2a28a70938717444e14a71951229c428c47359d5a384c74e8e2917a51cce399873514412ffe5668ea097fb2a2420b8bfa97d7272454384ab17d52fee5448545104d2ba61eb8ae8886f2a1c140843682f7060c0bd4bf98dd6279a5fbc82917eb208c3bc4bf1950e0a045f844138466104a5f9c245165625aa5f8c52f0899) (ReplayFast.packedGroup 6 0x34410081ff09320b52068cc4b01a21fe41168ba718a6197462187c50f8604ec01f83d318aa0b7c43d8151078e17dc28e89010a6a30b2068c49d0932200450e892305120004614860715063134249849f0936088c0cd824f02ae0ccc0ab813b04da0fe406883c284db2114439831f04d90cce171857f18a600e401f83c5076e1fdc3f7866305ea27744ae8b730df2113c1e085d5094a08fc04c898d0216051c08f83c885eb21145b681a5148228fc14c85f70d4208fc30e4299869e27d2136c23f1525099635281d8833f088c0cd823d15262b6c1f0413389261274541803305c604ec16f83d90086127c3bb85d5143a126c24c8c4d029a04d4540860701fe30a4099822d047e088a099c13302ae054453b851d0cba198429a820716fe20e443d886e82670f141e584990936312c549412b9512149c29b881c81ff2a24054813f0905034611f8ada81532a0c019877705ea0b8a021ca89026a07fc02183411655010e0648135041e031c0548043028e052424e80d1151205345418499092628741328a89026a2a0424e80d10152126c24f80c9041e031c49180430292181c0a68499092628a407f8801108a04ac449813313b627743458915127624c40cf87f1037e113c0d5426584ca000440088f7108a04ac3658893026610b434586e90ba2113c370886f0e860b8c3ac866684cb07fc5954217950237346e78a7912ae1f0c518878883cb16347158b251d1a27ec5298591106e212413681b38caa37d2017cc33164600bc1e44133893a1264400884512462a043038493093628740d9893b1262067c3fb87ef02661f1c3e287c3034a1a741af83d310de07cc5a841b3893a1264400884512462a2454086070936287448a829910e6277c52a8a59040a176420581d70cba198c3f7834f02961e2429a8a31103a2a545238a02834b21144d58b2d0881067e5408ba70aa6197433087c10f8a1f0c51a88a3113e081c1e9814b0d3a20420a5c7c50f861f1c43c83d28257127424c8a89026a03240218149018e248c05480ff10022114000849b093e085c10780d11502181c0a68493143a18f4489893b1262277c52a89db0bb204cc3e087c50f861f1c09584a50782052c60481d7110621ba0a5c65d085e1dfc0a582f10d3a186452384408297198c0f983d282672a0430384af0f121fbc29a8a31103a1a842268a47138226ba095c79d0f36269207fc1ff165502a609a8a8901520d0409a8a8903fe2caa069c9c1089902a624c813f03fe2caa03fc9db14da1a2a021c49d01a204d4107821701922a24540860703fe053454184990926127c50e830f018e248c0d98bdd0086135c26881510d96148c0618b2b0b3200044008845051201fc3fb87f10fde06a401e853b0152224c216844f07821a2c0ec89ab08921a94051856e8153127c24d8a1d0c7a0ccc36582f10fea244c13389db07a62db44d589bf06e101fe2a9865d0e2e296a021c0c9151204d454086071506124c491849f093a03445ee820f036604f410b820103fe126450e80c3165606940218a890932124c1a0814a80871024297852b0a12010c40080d303be079405481cf04ca23dc14484e7079213d4046808500b201fc055836f130d010e5448c4d026a07fc06380c91502181c54184931246127c24e80d117ba083c0d9813d01862cac0d28c1f1b4a347c0fc87d119ea337c58a8853016a31646768d011a2e34ac2a58a7f1c6a302c10b885b10d6125c4438ed90932126c50e8a9316420dcc094888f0072067c6198c93170e190462b8ceb0f4e2bfc411880d0ef214446d6872b0efa26546eb88ad18b63814021834104c9010e6dc8829105a380470c88b50682200402183d101fe04ac6fa8e1f106238b45ab858f037e32941a58e0b11ee0a2409984e7152213d4046899c80872a0c2bf8123063e2004422886f0baa04140468043014611222b7c9c90e5114ee1258974889f174445c44098932124c222434b911624d431e4265893204fa0d2c499093a287433786730b320a62068c0d112a5066e295840882972a24293844f0296147209ac14d1b4a2a0c76c8a89189a347c24c8493093a127c24d82650a9e25ac1108c0b049e055c0528a8119be1fe411985710c0e216c42985b9016a1ec41878c5916420a6c6768865092e221c09a849909363134132849f092612742dc849f093608844b580a502ae2a2424c8b1b0a562a0c249849d067a238c1e2898c826b38d44918373007e066c0d285e70cb632dc6498b87183e315c4cc85ef19d2329467a8c1315fe1da43e88d2b1a4e1a242a585110f4e29fc6d68823111e1cac3bc89950efa22b46eb8c5b1c0a0d2c66f85710ed21a243d388230ef22c8476c8a890932126c50e813b0a762a4c6dc831f026a04a44148e1f186620b44588e011c32211c7168e2916ae2c942c78b690ade382c58d858d0a5e21246fa8e8f1d4627ec54588e10b2617cc4ea86230fc616447568eaf1d522eac3b3434b8afe0d2c6fa8dff1c3222d44258a1d111616a40f982430d961cfa425ce0b1c2621345ab858f131a04ce099812b1866387c6128e29105e2c944248b691d1e3a8c4fd88e10b2617cc4ea86230fc6164441b84d30c1236e45458eac906f3a6474e884a8adf25dc41b8c0c84cb03240a68c4d0932124c24f849b124609942b7822d10e10996544815702a22af41138a710a42)))) (q (q (ReplayFast.packedGroup 6 0xf344a5449d8d8a1a8a24cc44d089214d461544938d1602644b8448d94ba1ffc3f04477867a2e12012c025150d110631d85ee835f2a0430381af0cba081c5bf4325994a0c92204c93d122d100e103866087bf08f43a143dd9512150447b84830a310dbe491865c86c3210c61743258ed60c921a5c5d116e90cce4f783c9064f387c1d58e20864b1a245258640863f222c53442f58d42246a16dce1f1c4227bc55a86d085ab17f430d426d8c0623aa077c2db01dd08f63ac876107a506be0d78a8283b320fc21641c5907e2dd20d7c575007e010661b8660805b00b4020419b845a08ec1134167905620b20b2c97d0f79057e1a08b2a82b7037c1d283c882a7387c1d38e20829b07cc32d413f9382271c54a4135989e0f02096c149035d04ae308861e81eb18d44b640ef90de2c3c43940d19192301a03fc76f07810146116823d044d010e3b8861a804b2a2462684990926127424f8a1d1506053409a81ff1502010c06880ef112a142403f8a89026a03bc28480d11c6a010c6d28c4d1a3e337c42d8a8103f21f4467a886b092e221c0ff8a831db21264249849d093e126c26984d509a2182423b8db9194a009426984d10a1222544918c4d15022a0c24c8493093a127c24d89350266244431a863913be276c02880330906000459c83c080a303fc31c86350a1211dc5408a8305be0b8c096844d088a11c40a4823303b2088c1e0824f107a25a402840259c16166419680330eee37d416f82e30baa00940968b0301ea18bc60f8e87089a1d9407f80f1175611c4591885304660f6c05a8cad0446302c62c8b89049e33b462b8d0119d2345c57f8d2b1a4e152c2888a7f1b5a37143958dc11112265444e8e03115e385c45b8e2d118a2d5c5668ea11d62164c2f989d50c461f8c2c88ead1d3a3a345928e291c2637fc62d8dd71bb229e423986bf136e324c41540f58926127424f8a8300661ddc2ea83e309aa12642688c4d093628740e280ff01ea08cc111824f08f501fe2cc83e300661ddc05482e30baa012c136863500fe11342228ba3029204ac333886f107e10b40ec83c082571b2c54086070f862bec4e58ba70dc61fe43ac81aa81eb0b7c171812d05a903be068892300862a2462681351502181c0fc814d15061264249849d093e126c50e812b1896066c09f815b0c6a18e434580ff0666059c0af816502a6055c0a885d7143e147430c87f90a6a1f5414d8553029203bc0198483100221140d2844918860eda077c1490d161b2c5408a1d05be0b8c1ee83df064e123407a82e315061ddc01282f5108a210c5628bb701de0dba17acbc918860d3a07ac483000220042ed8845154211244d2805b014603d20b3c68b0d962a045418a1d06e600e401984830002200421683c1108a0a240d281d9181e26940a48a45131a11240b383e509120d2c1e4415b81a2127c24e849309323134544813500860534095813f0336248c540860704022a0c24d826d09062004422828905ea057c0ad816502ae05442eb8a1f0a3a1f643fc85350cba310c2a98b7f007e1c5c55082df05c6016c1ee887b07be0c9c19242f5893a12645448c4d026a2a0c0a6804301a204ac0cd849f092604fc13684831002211424d8c4b12462a043038a1d081200ec01f865d0cc61fe43fb87ef04460c7c60782f50a56147217ac24f108a1b2c0d289a505ea290451f840305322a5443783610ba2071426d4409893a12645448c4d026a2a0c0a681f900860344095819b093e124c09f826d09062004422849b01fe1b2c6258a8105c60dcc44282330a56088c40e824f148e303c5b089511766276c4ae825f07a62b7c43d8bec876f27241e9436f8fba0c921a7c87b07a50d2e04683a507210cce3658a89046614ac111881d049e291c6078b6112a22ecc510883f04be10b40fe83d2863f276c4ee895d089e2b7a136c6cb12462a0430384990926127424f849b143a0f8c01987770baa071439e8743049e287c53b8ba70cc21f143e187970f2a090c25283d30d161cca0e2c9df0dee2b7a09fc0a9027e120a0cdc49b09323134544814d026a010c0958c4b12462a043038a830926127424f8a1d099213640cf819b038a120c31a86390c5e0004400868b078221140d286c912fe1abc1248b7b0ff208cc3918af506e62a4c3ea803f03420f9432d84490252131c33d41c589b2126c24c8c4d1512010c6258493093a07146268a890086248c5408607150600ec01f865d0ff21aba0e2c37304661aba0cfc22d047a088a0cdca8300661ddc1b981c50466175a099c88b126a245a095c0431512313409a8a830932124c24e849f09361344095854111ee1474241852b006603fc1b940d195120cf46268a89150604cc068849d1852010c09a814d0932124c24f849b0336312c5448a810c0e2a0c49186350c72241c48688e301fe0f1c1e2819f02ae05442eb851d0ff214d44a2829b05e209b41e9419f8d162a04541837300662ddc21683c1033e0762068ca89067a034216ac471089909b64cf8972833f05244c6419b8932124c24e849f015204fc241412395062b6c549857f02460f0a099c233033503fe11689cc81a3127424c8a89026a04cc2418801108a126c24f8493029a2a04303804301fe30a4541892301a2127424c8a89189a126c24f84931502181c0218c291506132426c8c4b033e1fe41168c5481a3) (q (ReplayFast.packedGroup 6 0x2c6c28c853502a214e45238607150e12f4601852b07da031c43880a512d61fe44918249160a1fd40a486cb089226345b08139074e026409183bb09d20e4c16184f5108a03944a540d395062a1c25e82a10dfe2a0450e8607124629b44888913019218d434589eb03ca192c326803b04622c0c4a782290292093c582842d0a6a0e04498883f01a61f043ce40d38d962db44d580d306e107961508a871502181c491891314da18d43458a83097a1bfc54481e514b61fe4216883f16da1e7c3d48ba683cb369468f8c93087a02d462c8cdf19da0c0c60f80f1170e315c6748c131a56152c53f8a8115fe349c2888dad0e56265467a82a1150e287430389231226032453686350d1627ac75c87d10dfe13b4488893b1d0e0fe454184bd1c6a3b6454486cb085a0004263883f0cae2db44d58a3f03ca3294580882b039206fc0e187f9136618dc54f8c430132024c4be89fb06ae14d41c088a9089a1a7c313851293f72c140a48aa10fbe2f422adc1471319144e4e5867a89db29b449189130c6a1a2c064891107f2181c54184bd0dfe287418282ff10c202a43b38a890d9610b460789ab0002209c52983bf028a0c3c22487f5090e122452483c88607248c2ad42a18dfe2a244af82a1067a15940638871014a087c1198157150e29c4608853906060f9c41f842c8607107c54184bd166629d454d42a18f722a245418a1d13f6151404b8245150e12f457c841d083e2fcc5958911029e144c1fc838b01be0e445898103004e2114181829f00d20a841e484f1028e13b409c844293f72a044af86ff15122a0c50e860712462a1c20e841f165627ac48889130c6a27ec325864d007608c4581894f0bae05241278b05085a0e04498893b0cae20fc59d8b6d06ae0dc43e3879c93f72a243dc8d1f150e3a1c20f841d1656248c489863512220fe454184bd1b4a324c21e80b510b2316466f8ced10ca125c4438c1f01e22e1c62b8ce9182634ac2a58a7f15022bfc69385111b5a371c444872b132a22b467a8e3512be1bfc76c8a890fa23a6450e8eb9085a131c32b883f1676303c5a68db903ca37046528b01037e072439b8103153e21bc0498b33006606b40a384330de23aa46e689fa953700cc1b948178cba2d6c330479d8eba205a0f2cdb918163694649843d016a216462c8ced10ca125c44380f1170e315c6748c131a56152c53f8dc7111222b45418e991c161da454587a710461de43be8a9b1052316c702879d1c2e3aa445a884d090e12244e588b716ae209453c8731159a20b40f24b4d950612f418280a914a62cca0f2cea11c02238470981e4969715c44bf8c0a960708c45814aed98b62bb454d4b478176153a58acb870ae22c544b08c0a8d8b047454941878d8a061a4cec3ed13392ce670f8e21161f0e9c1d78a92960700ec60d4b01838e3292077c30b01dd2bd620083c8959f10b44f04ac7847e08a255ec17d02f2131447b8b10957734ac2a54ab587620a8a2ecca83007617620c4c541077e16640c44aaf80b62c02555ccc118ad1ab60f186ac8197032c5a688f794ea23da545cc0b19261a2432084730e6129a625e8a8694cf05e40ae4a038bc2280a52dc913019209142eb4a5386862672524c08d07620e32066c0cd015118fe2e48cb88bff17fc31f4a038b32109c1df49fb8f3a27d66eb8c5a93db00ec56845f58c1617d2377c2f705fe1bba4c3cd13130d27563c08bd681532a0c16080a8939b18d456f463f8ee218fa4dbc77109490c3670f8e2106660ebc1d381e885730c3415c499d81260e2a090c1210209261e6e08d270a2236b24c0c1fb1d552516714894486470c8c19949718f861b8a4b7c0bf155901266e288890c8636947058dad0662370470f8e21142e23cc6e68dc51112190c6d28a831c1636b41988dc113de012450b47b19c1629e416d8ddb115e265445b8e03118a385c3d8496d8d1233aa4a9c8451349252e152829e928b2c943a349258d121e9a47ace1f1c4227bc15148eb8d86272c33648b18e8e20b40d98b2491472fdc416489d90522f5441648858636209242fcdaf1b810a8e47982a28bbb10b42ee484b9d523aac05189c9090e07bc408c811079121263d38bf4908f384c41bcdd718b637fa41ac1fd0d91029e0ab813d014e2b6a339c6730cc120ae48980c90d5d209665b8cb9152220461ff823c901b18bc20447e39c1634044e78d2b0a9629fc67e8d13111e37146938ddb0a2226546d688ad1b82285a3d8cacf13051e767058e050ec91e6e74687959c262c9a3bbcd270a210e561ca8bb714ad1dae148838a8ecf2a0c01c831305c51d9670b88b5109a22dc5ab88c5159a3a84758884f14a51d665cc89e68e6704a454942e585ca2a0a394c29110010eee54182bd168d0b7e54182bd015200cc1dd82de85cb15fc55582e48e3f324c7148b7113de0c9c4168a9110521c7c3bc46c993da2d2a351ca41130118f620f8b3314ea03120fdc48709120f220d9ce011c262dc40d98e28825b1e2c3c487f9025905660fd81588c471b0c4e589a68c3f1aac2574031806200aa30ec0971575186e51a8a311529096e3e2825a85e720a441642d185e60b444d545e78ede176e3b883c08bb32a0c1e682de8aeb34243e48d0a814b087c05282208adf120c10f45378486196a269ca810fe225bc4a283d289a337344ab8dce898f20d4412449f867a) (ReplayFast.packedGroup 6 0x33b46058571170e315c6748c131a56152c53f80a514aa2a242b38257183e2a043038ed910b2219424b88870fa2382c652829f0d961da4064830313aa029452c8a551246181c71a8e991d72245c168886710c20cc43a189ab1c3e215c71041c39b7237144448e8703863aa475584891392272c16d8a790e62376c32089950f0222b468988af1a4e22dc2888dad1b82375c62d8e051c2e38b45ab8747164a06cc714882d1c2620a46ff87791bea208c29787a719ea13960fc864483873694649843d016a216462c8ced10ca347c24b8887181615c45c38c5719d2304c695854b14fe37144448e351db22a2470581c303f233d457f8cfd1a4e2b5c28889951b5a22b44c48dc109d1070e6058571170e315c6748e351512347c64984e519fa1e0467a83030a8a09143b48a7112d632940af81730386051420f87de89d30a9462d44e59b4a324c21e80b510b231646768865092e221c2b88b8718ae33a46098d2b0a9629fc6e288891db22a247058d1315ae349c4ca8511115a26246d6804918b637046fa82a50a5e191467a444392621f1c3c444338c6a100e31c868a877705cc124887112d61fe4064865c870308040ff84831666076a14fc6cb150612f45448a8112d6093c23d874510c60d7460789ab13fa29c452982ab13fe0d042cc8b3307fa2c441f981450b3e13fc43880a98ff22c12052c92313c2244c53686350d15016e6d28c93087a02d442c8c5919be33b44328d1f092e221c54087d1151202940fc8cf51a02345c695854b14fe2a0c54384bd00b607fc1008a750bb2302c2b88b8718ae33a457f8d270a2236b46e388890e56265445683ed15b2031c1948df51c06382c70b88b50dfe02a46dc8dc1143a1dcc14f8c1f054a316c4268e870ae63b6475c86fd05be10b43458001107e195c59d8483006603144b382e3194a2f24017819d0cce0dc60a38489069f112457c844285bf307c68f863508be17d404c802f194a07244d9402f9c1637fc7098c0b0ae22a0c25e8da51d32324c3b483030f4e208c3bc882905be063c20084730ca623144c18eb11d422b342c481b31c523094193802e85bf0a8441682de8607302c6498a8b0d12001445e42df9d32382c0d9882f0b121d1c56685811d4227bc4708b931d62260a16ac2510e7d0a7e16a893d04dd085e7548eab1396122453c41f1950612f41008305019a120c0f7cb330e3904f654181ff040229d419e84bd05be120c599872880b7369468f8a81151202940fc8cdf0dfe2a1c054829f183e03c45c38c5719d22bfc69385111b5a36e471a8a83097a33d456c87731db2324c21e80b510b231646768865092e221c7058a1d0c0e0c0c01d823112fe02c4581894f151a088c07f8149027a093c0ab86fd0dee1b2c27584ef03e23a1c10b8a810c0e337c6748e350fa236945418e991d72273431a8a5514b217d402d87e31d523aac0f7884a842f10b434584c7107e195c59d8b6d147e290410b864d10361f144be823d0b961cfa10bc14912462a043038cdf19d238d43e88da515063a6475c8913122e2954498821714f2067402d42178fc63aa44e084330f8e085c35043039b823694649843d016a216462c8cdf19da219424b888715021f446808d171a56152c53f8dc5111203c45c38c5719d233f456b8995115a2a0c74c8eb918163a1c1528c5b1c0a262470b8ea91d5622d442689c90912272c45b8b570e6229e43a3864106062c9210bc7ef174d07be4e580190cf5016e6e682a1042e016c3aa81ee86071e9c45181b285a33aac75489c71382244c48b8a550d422e545b142a59926054c1528779033a070441187310c821e9a152ca831926054c6eb87791b9a373c41187dd0f4e2c8c32042a19b9a373c5d7834e853f17fc49e826f885a09ae41f83ac84af248c40640a9950612f40ff82010bc202a41a0841d0e5102a60ff8483165602a20edc5990e51054e6d28bcd1505029637f8a891502287405289d90ace054c19e8b470c0e2a1c6008a71148e031c438896b0ff223ec487824f0cba198410386cb18222884531897d107e095c3dd4177937e28da0a9cda51a3e324c21e80b518b2337c6768a89014a159c58a8c5719d2304c695854b14fe38d44ec86ff1db221644328497110e2a043e88a831d32382c50e8eb90c0e248c54388710ff208cc1168231181615c41508c1f1d0e054c50e80a513b22a242b38a870dfe21c43fc8e871502181c4918231045a08cc54184bd1b4a347c649843d016a316466f8ced162a315c6748c131a56152c53f8e351db221644328497110e1f4474c8eb907ce05a40bb87710c6a117c2fa89170cba198404c83f9007e081c32984fd0b7a13cc36582d1172e107420f8b3316562fcc054896b19ea2bfc6dc81570492349c3f184e50a2237346e78b2109ea012418d885d0a720a946fa829f15dd054e0a98a83097a2a2406180c9017a19743308b3303b600fc1038b1b172e13f429a852f0b7a2c1417883fd09e6052413784ff04d6143422489cb0c49054e2f7896b19ea2bfc0ab8b011a4e1da4288842d1b5a131c41f872b1b8e2a2c607899511121e9c53888ad10460cb43bc8df50efa380c5378e1718b622d44c48dff109a22dc3388e1316ae054c4a242d185a21432150c62f0ce6245a0f2ca810ee218d4072cb7d01a7100c32e40a58dfe2a245418a81143a0a84069833d0aca))) (q (q (ReplayFast.packedGroup 6 0x15047058eb91816181c1528c5b1c0a385c45a884d16ae163c5438e870a4612f45668df508921ad422685951bfe052429a8e8d1c262c1459287ef1c520b6c39287c30d8626fc3ab86e28ab7156c543416f82de27322edce0b05b629e47168dd716ae316c5668dff0f3616522dfc5cb0e8502a60d58aa1015116e6541802f08ae11842df8a87097a112422681490a6a16e22dfca811db2324c21e80b510b2316466f8ced10ca347c24b8cf51a021f4468b8d2b0a9615f412b8c1f01e22e1c62b8ce915fe349c2888b670b4236e46e2888919fa369456b8995115a36b46e08a8309da38d4017845708c2382c50e8eb91816181c4918a6d014a0a9448986ff18b6032431a80ff1c0a1a2c70b89eb116a21345cc8b570b1e2a1c7438bf1089211345668df5029214d4293852b0b2a37fc5828e8d1c261fe43248b251056088c61a8ca502ae2c8438f45b99502181c4918b050c9a244a2d0c4ed005e11a423584610a820fd452984f31505156e2268ac9088d13ce279834105762002279ca810c0e150458884ef1406120c3ef859f09e321c40a480a889df030c61c44ed829e00bc234846b08ae118450e8a8309772b642ac85671502181c4918a6d1222029448983f90dfe18d434589eb17322c242a08a53000212ec1df8a8717e2112435a844d0066052429a85070a4e2c143fa878d176e1fe41d383ab129e13ae0f483c88977024454343cf8a6a14bc36a4239897614ac1e78239101d13a65438115022e156c2d044cf986610ee0938732886714d42978c3e877725f43cb879314410d4e4a1895107a50b7e52382a995120cf453842a397661fe43c54243849e1d120f9c24303e61cfa14fc5d10d1508ae1518778840f3aa475586530912121c39341f18d3e196a0edc0bd01862cac0a28b8a838700e460c417185521cfa0acc17102b1058e54481f90aca29c20b0c4f102c605820cac17902fa076c588407f80660b8a017c02f15021f9c3b6863b0df6123202dc22d045500be5418a87097a2a240e18565067a2a0430383ed018e248c03f895f12b62574625802f02e609240cf896b14461dcc10081ff174e126453a87c30272238c1948adb02a2207429a843b0d622c1410384fe805f070c5438a810c0e01fc4af802f15120cf42b28a83018e12f417f8bcf027a238c538896b078a0f2c0a8823f131a06542dc402f9b72369468f87d1192610f405a8c5919be33b4544833d0aca167467a8d011a2e34ac2a58a7f1d0e0fb454180c7124612f402d8ed910b2219424b88871c16287475c8ca516e6307c0788b8718ae33a457f8d270a2236b43958dc7132a22244568dc103e21dcc10081ff14ea17641948c0b1bea0a947018c5b1c2e37fc45a884d1c2615cc16f802f0d1606740c681c107c61b4439884831c521c742c482890e8e20942c08551105d081e2df883283e31b2c4ae895b12be2a242b28a7116a625ac6018a470a6a093c178847b137225f42e885db0f7501fe0e18a8915062a1c25e805b150228744f089e714aa01fc1f68a890aca2a0c0638a810c0e12f450e8305179e07c409e8033053d01fe6dc82070bb225fc16482c3090601fa103ca89067a159454180c713c2243c4918a810c0e12f466f835302e609244b58a230ee608040ff865d0cc218f453a820709322e9c062897d090627241dd43539b4a324c21e80b510b2316467688651a3e125c4438c0b0ae22e1c62b8ce9182634ac2a58a7f1b8a22241f68a890aca2a0c0638ed90fa2382c75c8ca516e61da460f83030f02344c56b8d27132a14444568dad1b8201fc0fc820103fe33d453a87a7054a0ca44118c5b1bea1de47028dff1d0e20a470b8e13116a21342b9802f033a06340e086d10e6238a42c487470b0220bc41683530aa101fe36580c71512159419e8a71180225ac6088a47049e2d8441c883f08f626e4364897d0ba2182c03f87ba85cb28fc51b41f182e62a242b2833d15060bfc17b84e3099e07c41728a7100a214e456d43bb834a1c72198cdcd10fe373a09eca83057a04f40be83808387016c76c8a891b4a324c21e80b510b2316466f8ced10ca347c24b888715021f445418e0b143a3ae471a8a87097a070c11886ef1b7202942b3897f075232945b98cf5183e34040788d17170e1da46958c570a9633a453f8aff19fa3714693888915ae14444ca8dad115a0cc474343539b9a22146e743319b8236945418e9906623aa475584891392272c2438a7905b620946eb88af0d12316c45b87a71c0a208c70b8779109a20a45ab88b086632a0c4c48a1718b637346e78153060f21ec18d82d18ef22094151c9251045070e5438e3500b63b645448da5192610f405a885918b2337c67688651a3e125c4438a810fa22a0c74c8e0b143a3ae46058257014a15c460f8567170e315c6748c131a56152c53f81c31b4a347c649843d016a316466f8ced181615c45c38c5719d2304c695854b14fe2a2450e805b014a159c12b8c1f12462a043038a83150e12f476c885910ca125c44387d11c160c1418382ff05ee1d9c17282e3007e00cc74382a315120cb429783530726024c5998b1b0e52120a151cdf507020eec65284e90d961da44af830316361e0429a8d130fea349c28884331246181c71a8e991d72245c168866310ce0cc43a18e1f13de090c15144e993ce3a1c6d28d1f192610f405a8c5919be) (ReplayFast.packedGroup 6 0x190c45788b70eee36b43958dc10fb2385c7168b57159a16547468b251c52384c6ff89f50b7237346e78baf105221ec18d87cf05a1212653a8ae3068e0f0a275c5410a310ec65408cdf0fa221221d3c3b1074e13aa0b0c16109cd1bbe24d86ee90b30cb41cc839090af126c37747a5992610f405a8ced0ae21dd4652876909a633a468187a50016219455d857d11362d9c6e28ddb0fbe36b46e089f50fba1d9470b8ea91d5622d44268487139222dc5ab8825159a1af45328bf51d1a20a4592882d0365212e049810a89d313a454347658fba1d9222ac455150d079e65b81e7197120ce0a4834e8ddf1bbc017463f8c7e32da415c2d11051208e58885d688d732dc11e8cb8854b0d1c49640a5814a2a2454085670246119c235845708c20a920b6c4bd150d05a60b68169169d207e00b80131715015e2ea884500ad05be0b4816e8fc300440078af08afb21f42be4497892e15f22f9c497110d160e2f985828af317cc2bc47df932a22b23eec9951c091f664ca8e0288bb117462c40b5816a31622a5cd2d0a95134e6618c5685cf0bc426941a5852e0692096c2e702591a8e3ec8a888bff20143514441819211022abcae9150515560b4855489ff286c5c14239912617fa0acc41f02b102be2ab8238808717ec0214031815e00c2195c929103d09c6138832a884f052427f41b3836627e2152ca8309de2a241528b5f03fe120c2f084270a12156a152c6070b3e1f740bc82a48fbb21c43fc8b0502921f7c15240a5814a2a0c371812308c2115c54487dd08ce0af454484ef150e0d3c0a285ad14e224b424140cd82fa033207ac68b0fc1029650e80a5005e048c54487dd15061bfc37b86fd150213bc230845708ce181c54480f5078200042418a870b3e21c425e87f9101f2f6c1a7480d8b5a1462277c17d09dd1f76541802f024615942b3845708c228743ee80a48fc30f041a7876f02922e723eec6cb148a248c37f8b370fba0324534834f089a2fc454081490a6a181c3fa8b05117e1fe45b085d68fbb248c2b2856712250d3e1a78a86881b237c20644e9822a045c53084e909221206240855a827f04fc755479f808e04940834287850e2002091c02f063e048a0bac2ff0c890316164817501891e764c08ea88da72704755467b8ffe1db43f0464585ee30f45e744fb9d523aac4e38eab0ca62e544e086d289c71754081419f9666146a091ca890cf625fc54184fb1502181c54384bd12be19142b2867b02e600bc12480c70d5e087c511819f04661dcc0ff8201174e126453a87c30f8a04e406285ad1246309c091815109c61884623863d926a261227dca8115062874017867b0c8a1e7454384bd0aca05cc0cf860704921abc10f8a2304661dcc0ff820114ea18f406284990b5a04e4613812309c613ea3cec0c70c891e663cc87888f3718d431c83c089f7248c522884309f624d44d788730516267c18585a707a6183c46a47978a5e2c6a3c9c935122119163228a808ef310b42eb861316c11d9e46e880a8e671a243c04727926a2eb224acb110929168659285a08e3f09140fc896a8ddf24d459b46c38aca1b0a33dc67b15011b8e25e8a868cf72a24017867b0c891b0e0fc8abe8cf72a0c06383ed0aca0cf43038a1d148a03d4339842d0d8619cc5228329057a210c49a867a8d872a1c361813d108624d433d46c38d9629144b5824f16c226e4068860f0d9214d45a9467b975a04d2339ca451082256c5b64645805e03d449186450d1618e409946458d96291427d4637948a185440186cb14c510c621885888c171fe44a745ef970e315a2dccdd918b516867468b6914c900be2d08a81005e1db43f387ff0559168637d802e88ab11c422a4551846205e461045118eda1f9c31d848d8df61232279c7d11a2500be0178a8889e329d44b344ed8ae2294460544bb927a28920c3c803030d04ee09d82dc88ab12442ad4359986a04946194091950e104425e84ef0122280a191c551105a30d46198b231b9a373c34887dc854b159c2cd415387ea294a048c091028a1154224402f805e054c15284610aca0cf42ce42a582a607e4017846b08c215045408245054a00bc2358a8308d2115c2308a1d029e12ea152c59f12d6030c303859b02f213c43ef425796c225aa0a9c1530aca0cf4017846908c2150454182570176127c4ce82c305922af424a42579506054c2b2833d005e11a423584610a822a0430383ed018e26743c6838b157a13cc49180990a3a1464065853506b21dcc0ff80f7145e0bc45c88a7504460f743fc83e316fa267c345897512e60abc4828b088197159419e85410a3207fc10080cb14ea259c1ee4153992610f405a885918b2337c67688651a3e125c67a8d0115021f4468b8d2b0a9615f412b8c1f01e22e1c62b8ce915fe349c2888b670b4236e46e2888909da33f471a802f08c215047058eb9150636946d68ad71b8226544568ed9054a25fc6528769150e3a1c29184bd1bea1ad47018e17116a22dc2ed84730d121e9c411877902a620a462d8dff109a384c5ab8acd0b2a3a3459281b31c520c8c41642a58b723b6452a8a59192610f405a885918b2337c67688651a3e125c67a8d0115021f4468b8d2b0a9615f412b8c1f01e22e1c62b8ce915fe349c2888b670b4236e46e2888919fa369456b8995115a36b46e08a8309da38d4017845708c2)) (q (ReplayFast.packedGroup 6 0x940fe8893112a13bc5438a19059a11ea147c1ff040217841c041fd8d961d140fe847b15021f4467a8c93087a02d466f8ced1a02345c005886b157615f475c8ed91116382c5a08893112a32946568b730ba2307c0b6868b077203c44f389e1062e2a1c7438149051e1da41ae837d1212291c36884d314e233a41008aff05a227f46fa8a01114e1a8c2b6817d0066281427e8b0317490ee6449840b0d1612721d8c3210e1613a218bc6cb03fa08963d982250f750b3617f85d110c60e043458c0f14e10a5e0588a1e84f301cc37e86f70815097e10080bd12d5089612f845481230244112876d1501052e43b814a844b2a042ec8090835f0634368409180e62a2454180911db2225412c87731a3e287414b85670ac6159475c888b11222d0421686c713c215044f28a871d0e09e45408cdf1732148c20586b51bea0f8c0d785410fa233d4649843d016a33b46808d171576369453f800b10d615f46dc8dc51112190c2e88e0b1c6a28746528cad0bda18e460f80e901e20fe43b484d319d233f423489a115ae2edc43787d90de2385c6e688b5116e089214bc09100e62a2444a87730a8229c454342258fa233d42698225027b37044fa8dff109a384c5ab85a1062e38a40e581970da1024654480910aca01cc5418895150e104425e8a810d6a181c2288a83097a10442b28a1d12022244449842d0a820cec1548511040207fc09e8483019629d401985d505c621b41d88666819b08040ff848314ea2002048cda51a3e2a0c5448a810fa233d4649843d016a337c6768d011a2e2aec53f800b10d617cc039888b0a82225454384110a3a14d43038ed91c16224c44889231c6a00946528cad052e159c56c85ed183e03c43b484d319d22bfc3bb8dad1b8e22240668ae705fe054c0ca8090819b10b450e89e113ca2a1c2088a83097a1ad466f8a810c123a1c75c80cd175603d436584ff13420d3c24c85d10e862eb40a487f706ba110a14bc541112a2a1c208851d0a6a2a0c25e86b50a4629c410081ff052e2f3c01982cc852f2a043038df5150e10443048e871116150476c8891112610b40128eb9112a28746dc8dc51112190c1de83e30c7217441df842f052e16c41d883b90f1a174454086071bea3a1c3d88bab0d9611ec1a784990e8620140a487f706ba1adc3c4880712fa0bac5f643bd95023b64449889111163ae420580f512821ec20d7cae70a82054c0d7407f95060b0403f43b993ce27944d088fd17590ec654086bf0f861d0c1478788859b150428c83dd040207fc2f042a5849e031c4b541af812205e450140f5885a2eac345875901e9055e6748afe819b36e46e28da519ea134c6748cfd15fe2b5c3bb87df0eca36b4066407380e6009409140cd950633d46e089f5060e1f2c53c40a58b4e1d7c2d74073876202940128a8910ae2a1c2088a81035e01cc57b831b150e2a0c25e8411019a2a0c0ff820114ea2a1c20880c71246287449a891b0c72055c234846710861a2c584871d0a2221a46228b76835f2a1c2088a83097a0c3c2288145077a0ee461d85ac80e70ec40528a8910ae2a1c54184bd082201cc0d78773063506be42b8a87150612f42c1841106362a1c2088a8314aa29644918a810c0e1fd43e782f1121e2bdc25e820103fe29d40d787f9019a2a0c52e81ff040229d41788905150e2a0425e8a1d059a031c44088830b5225f42bf89690772114a066c0cd054a120a3e7c8d71502181c2d787c70fde1e2a166c977138621cc2d4883d059917663ff86fb0559160e54384111891002649b8a43100a0022288c17d02f2120c40642cd92820f02152c2cd05490d7e23c8bc4814b02940128122814b02942888a80814b2a1c05284bd150502961d88793004a0ec40528a89150e10445408af70c0e296452a8923143a24d40998639148a1b2c22b89850d16289c5e2834f089a0d7c0a48535160a1f3c3fa4569863a20a2274c9f50ec911564d68a2112ca0f4a1d8c025005d085e45b8b57159a1d1c7508b2511c206cc4c1882d042e3ac218eccf507610c5e7148b71064e20ac41642dd8b0615a2112cce910fd055e5438411133502be4b985cb115901ce54380250246104435a86ef015e265411880bb1506176416482c300760f342a88a75090604ec16e8225047e055c22a84e9062e0c7407080730791114e543841115021144127896b0bae1dcc1008b111002114c1a781490c0e1e224cdc50908ae156a4caca810df61db43ff82ad8fce0ab24c6c08d0215028e54381470892028c0d6489b9246226a4a0ca810f861dbc35287888ec31d8439f44518a6a1142267c4cf18690eae421894107590e9e1d583a68b1338a42c449898f961cc24c0c99b0e7d252e5b38dc4928b38ac2c4492d8d9607f445f8a3f0d9124a62cc8aac8ecf2c643de46038c061d9a45fc6cb03fa1d1443e83d2917b30d434f8c329163291c5bd88450f6602641c948ad84a21d0a451c5451571226e3178408909737045fa8dae815b02b44254887898e0f4a2c5c6cb144115e62bc858a910b1b044d343079b4a2a0c4fa85b91b9a373c183882890ff36b457f877690fb1d543ab8a948c4f17543a146058c0a183c313487b88ce118428c485d95fa146a15ec2bd165d1f3e3f785ae82772a0c25b813a8b2b03c43b444eb9bb61f6218dc33d09d50b466dc8da515062aec53f8dc51112) (ReplayFast.packedGroup 6 0x224c4488e350ab23ae426f84cd02e625fc0df8c0b0c0e17b40548c1f099e190418e825903fa03d2067c77312d5032e54180cf00e6012444a8107019638d2083c07300922a0454480cf1116138468f87d119ea324c21e80b519be33b46808d17157627c42768775155633a457f877716ce002c435857d1b7237144448cfd1b4a36b456b8dc10fbe22542a08461103a14d443d877308ae382c76c8a8100e6135475c8a871d0e19e425e8df50d6a0d3c3ec81491c2e22d445b85db0f86181c3c440cf950601cc02484d509c200bc49a884310d201cc5448a870822115c2ad84bd069e05140b980cf0ee621ec0af82490d51033e03984d515022a24543841108ae156c29a802f09c224d44c28205097a2fc452286cb0e761eec299897c80932a0c54480490ace158c09e86e310ae0a7c544804910ae224c2b185671d3204f46dc89e10d8e27943458b991d0e2a1c68f807313e2324c5a58775155633d421e80b519de34044e78abb1502337c6748aff0eee2d9c00588650afa371444485630aca215c4458e0b1db22d0471a8eb90ab2159c0a78cfd02e625fc0e381c9037e181c2f68639089e369407480a3129e2a846d68ad707f21fe411682131b821f7c0838b050cc22a7c1d88129024a14d41e4848115250126543807300922a04067860715122a0c17b84bd00fe0a3c17f8173049205b44b587f901921912024ca81019e181c0918b4111260094544889500e62d2c09e8a8300922404486890b0d8e2784168868a809336945418c0b16823ae44f88c930eea2aac68f8e3502a217b452a8a59127a2a0406e862f1a3e27c46498775155633d421e80b519de34044e78abb19be33a457f877716ce002c432857d1b723694541860711163b645a087d11d3205cc74386cb075a2c5c40185d3107228e44a6874902ea0f4c3aa82ab0fc601246e68df512ae2294450830282a336e476c888b1d720542168c3e3018e0924511896b0cba03340eb82d0860728fc40942e38e1221b20a8cc1f19ea324c21e80b519de34044e78abb1502337c6748aff0eee2d9c00588650afa37144448cfd15ae1f7c6d68dc11c161f4474c8e8702a220a418e8641186a30cc5918697024a1a441038bd50fc5033e03981730462071c0df89bb019e253a168c84510d10b365fa87d1150109666d7872b1b821f7c12c8764824700940914279951210442a085e283772a043d681ba84b32a642dc42178dde2a220ddc7d117e904f609e8893112210b2065ca890a822a040b98a87082212f4538833b08a2032c3b98483037600cc30380908367031c3574175840e194c0e880390c16251a0b6c4ef051e21c20a8ce87150e3a642dc87dd1c2e22d44268216827b009401780730246138449a88430e6e21a2048c94f15422e82039c17500e61db45404073994a01cc048817502a20964448842d1d0e2a1c54485651c6a15642b38d1f0936053c50c8e99192610f46568cf51502337c3e8876f081627940868b99183e03c43b484d319d22bfc3bb8a831a3e324c21e80b519da340468b8abb16ce32946568c1f01e21da42698ce919fa002c435857d1432278476c888b1c163ae42e8829f1b7237146d2888915ae36b43ef8dc1060e0ec43ee87651c2e3aa475588b50912272c242898f116e29e42678bad10de1e9409e88ff0cce302c6fa844f07ae30620a8c17502a21db45404151950201cc0ba8259112210b43b7840b0ee6009475c88951116382c0a88a190d960bfc17b85d10e7a093c4b580c9089e2a0c0b682e282a32a043e88cf5192610f405a8cdf19da340468b800b10d6347c55d857d07c63b645448a190d9632946568db916e6174460f873d01e2093c152876912d6097c71a84d3016233a4605830315fe0c743bb8a831b4a36bc5b3877d10521cac6e3830711121f743ef8e17116a21345ab858f0e8e2a1c5928a711666312c0d981510a3620b4191852b03ce2c820bac1750ffe01cc44988910dea0ab4540417580e62a240ba85650ace024454182790ac61b8c71a8d1f14323a64649843d194a32b467a80b500162a0466f87d119da21ac6808d17157615f416688030ffa307c078876909a633a467e8aff0eee2d9c14f889315023a1c54387d119be3b644458e0b11223ae43658cf51b722c1c0ca8dc50d8e2794345874311120d746d28dad15ae37043ef83070fba1d9470b8ea91d5622d44e5898f091227244e388b7175a21bc53c813d0d4209446fa83a312fa229c5d342cd943201cc54481751126159c13c85631122065423d429f91262244583868b179e07f631c844e832b0a7c5834175804a01cc4498a831512225413c8a1903fa093c12f81751c6a240448582a513c21b1c0ff8a870d1629d41f18381019a21145d6417583fa2a241278d1f004a01cc5418091032a05d45434195950e2a043e88cf5192610f405a8cdf19da340468b8abb194a32b44018c1f01e21da42698ce915fe1ddc5b3800b10d615f46dc8dc5111233f475c8ed91116382c74c8e871b4a36b456b8dc10fbe0c1c3ee8e17116a213445b8b570e8e2b345928ea1036623844c18eb11d523aac4e48489090e272c53c8825105a1a242b44175950213bc12f84bd16660a3c4b580b10c0e032412f82ff032a21c43fc817483fb0094039889304f2286423d81fd1c6a242c4f085d10d1507f603980911432347c13c8a891506))))) (q (q (q (ReplayFast.packedGroup 6 0x8e441c868b01de26aa148c8030d96291c2e2822504ff1844345421b877e16643b54189942a2dca05bc3f5012e0a4422140b38ae21da203cc0b302fa01e405984830436055c2f780f1183e000437f8a130ba605cc3768629127a02da07ec2c1101502de2e98803016d036e2e98803127a02de4a6827e80f302cc03c8023192610f40fc8201162205f410d817302ae32942f786ff195a2aac07e80b70b2e036c37840b7950e02dc54140fd81e2307c401801f097203f4366870881fb16640788c1f052618142a083f5072a11ba059c0b3150103ee649843d02ae2d2c65289d30a9502ce1568ad90ae2302c0788c1f01f603f43f380b281fb0ab42b88c0b01f603c460f80b30c5a1dcc24640b3816607fc10082310bae040407e8a83079a00ec42440fb95060ab40788c1f10061d1c49e85710ba625342708157192610f45a58ca5195a2aac2358c0b016208c42eb80fb020208040ff82d30062120c0c48a2d02662a12160c285061d0ab62f781570ffe023e37d8773055a2a02011c73901861ce43ac8023150600cc047895f0afe105c543408f802200340ab8b1115ca17bc07e87650ae1008e3ac873900220034287851712be008c54182c103060eac2bf84bb02ae023c42285ef071615c407d876585fe302a3afc1d50e911d764e283d28eb3307c07885ef02ae1384540473984022ccc543472f8e721cbc6528cb90a95055e68f81570eed0b4e25d8a1305a62c5a0dcc1b911c91d5e591835915ea1cc22a5ccad155514560ab854a811f14540478d1f0eee055c2f780f10ae2307c605810100cd0726491863503911d1e078862f183d155e1628800848f2a0c1658556847708ec1238a928e5726a45a489a68e532a242a084110a451a2615f86888267248c09947239a02345a35fc6bf173d1c2e65b8cb90eba1d8c54a470994262d52360c6c114121d5c3a446e184a21d220e8c1d100721b8237aca0f13611bc60248a848dcb247c48b44559512167457984548a3714d428d46e3807207440d546d389c22a02102c20510e51b3e48a8b4312251ae625e86b88d8f2a141cd83068d730734473839b0072253a354c79715111a262558a4c8cf312ac514467795060f5c01d8854808313fc020403f807e1c540d4466b89560094253427397ba2a0a0aac2731785050e0a181548ccf051c1e4464595060a040e1449d8dca1272319c7d117e90e5e196839b072d185659983bf0b32168e13b87288307060c165896688e32a1c20884710895135e2e3874f0b45085e12384d7042d182e4e588848c0b1dcc0fc80348c071aac4b845fd92fa169c30283d28bcb093c12489b88bbf183c46e88d482af07e45408cdf02ad10565438145082a11222edc2450c39176612787ff0445171652386cb14c516b60ff8c30810f2a24241863080eb01d404387868b4314d440e458589921364549441b877e106c61845838ea6136a2bfca5d129115de50784c28a9f2c442a7456d8b8a10ba2b4ca0d13c1157e12782490df114fe544885d0a3d14ce14e83f5072d14465ca813e817f004400785d5017e259a27fc66507d700fc541426987d609ea0a8c53902a1098613482610f6913f60198a8c89e71fe43f3822086530fb4194445d88ba32dc05a843d19262b4c65c44bf950e12fc4fe44c5950600fc27e40f5898a03d20b0ca1d02c10b462c282d0829f053c54444e994262fe2034c17f00d1139e3018a8486370c6c54444e18eda176226fc00f103d135650e84e688ab2a243198518816f0aec22a40ab80f602aa044c343040202dc04444cd8ece1eea14fc24f053d066e0fc819a8973007400c8a90803f008400f8a9089371dcc29a851a8933291c39144898ff615da120ca810c021f5208dc2410236098a240c07715b911ee25889ec88c72f1c557836c88c31b3c1df445787ea041222ac2931041114e544833d02c511465068b308887005c00885990a8a0e2a1f7c3f907da24521eec5670a350ef64ae8a0f0cd5070e541831303850ee60dd898917e90e3e4228843071d045e08b83e502110ec654383c904fa177a168c2d10eed0eb67158b24874f2a1c1408ba28747034c2f24381875e0e9a1becbcb150d0da6088898c86cf1514547427584ea1784394433b8ff208c432e40698dfe283c4f34067885625ac10082fe80bb019c02e839080bf01a402f83908647257c5078b30863b1dbc24e4307950a0da41b3430399d2340c4e742ff8462208a030c061097201a4031836680c30174030836685ef181c491866080d724d4421886880cb01ac032836681570e7c046811101550b462b88853195a2aac67586b909e62a0209fc13f1d510a7e04c867702050a3e1c883f910d109e61cd88e7112d09662588a4e812b027404a834e81430284222421787de14fc2af41fd8c8622ba0e4c5fd1615071e5038748837f2c944238e2882eb0264231416d88fa14020afc6150b4e20ec52288d482a314f4549414f8a8a2efa045c111011504f61fa861c82471b4c75441079a26152a07ac8f7077d032e4af89e080e726bc59689aa809328740248a810eda1762024cd1f15021f4467a8c93087a02d466f8ced1a02345c55d807313e22a245a58775155633a457f877716ce002c435857d009213846dc8dc5111204f4065856709aa15945438217112a2b6444582790a4e14d430489e517323a1c7058ed91682) (q (ReplayFast.packedGroup 6 0x3a8a406ce191c5d1f7e70b88b28f97385c717400b801621aa378c00b10c9164e76c885089e33b642c9434d9db20d32147cac3051d040608083c0801b00342784689801a24a230ac6391171029646b80a48a931bc45424529865a14a225ac7cb1511103e207868888bf224c22f42538a92094a0b6c4b502d9111e2238a868b8b171430a451782f2145a2e2c4d30b891ec600c87de8f5b184c59a418183022aaa174c4bd05d11a3e3d88a868a23144434787ac848f2a0c14082469003012c0c147fb87320f441b647ef812613da3f3c833095d1f8e046811f02111f7e00d82068dcf02341c6468d89a21a345ea43e98a820fa233dca0f0b150f6637383d90cf51f7661a869718651f6661a8c3306b21a5c47a475b956a0e3233dc87d0eb50e3e52e87e70c7619ea147c38f051d1a1e0ac8598821f1a1c08746fb824622f233dc6fb0cf515fe6d78dc10afd11be54384bd088e0b5c36b418d9a1611bc684401b831a063c15040198032006c3b545159b4a1da201ac629006a145233bca8300760f5c140867715d630623ebc3eb129d1cce39987468fab0fec6ff4741995a1d02322c3f9127a275a13aca8515060db4322839a802f0cb400b841d04e903e607c855a8f9f27d433c46f1850214bc5e341c395062a1c25e8a850a5e0a040e18bc70de101de54283d700ee0d923b4cdad0ed1154e44685528b7b25b439944c5807613fa1fec4c5084e0ff42de47cb8a82104440e47b590f22052082c08d023e04123b4c6590ed11ece1fc83ed12211ec620f837c89472a8440d43c78b4a129a1b6ca85050214bc1b64365950a0a042978364866b257c37f84a313c10af619a83c705791eb65ca86530d2a04fa174c28105d11eae41f820480d7283403547a787f224d404b80de823732dc65c81e702362a42294c5390a5214723d2c0e119c20c0a397c5d50e5d0e361c68af307251e5e20b88268d6715943594781840206423bec0b3124a2fd46dc82f3091a309223ac14908e91dde6d7877c859316941644775912a14623b6ca5914162e020f0c605124a2c8c31f416d83c205b2296c4b10a591dae5ec8a82861f134c1878c928dcb3294372476989d61af460b8dc08ecf025c013431986322f94405445395121514229476583f22ff23acc563082e129a2b8c1f9151110de0a48a870a5e10da1dbc9a70c160eda269c5711556134c56a80b28d67031c124821e87631acc1d8474795021f445eb4741955627c239cc92513e111ee4c889970e89027e23d809f15651cbe029873c853b150414e8152814b236c43e80a48e5b1f94503425387ee094a27bc05309ed052e0a5897c8e1324d444c88d488bf18d422f42b984fa0ae2223c44b15c2111a378cbf10142295a376c93d177503c60788aab09a62b542ca46e58aaa32b4269830f19261652160c85b0581173e005862910ca03842e741818aaa060235ecddd0fb119e66ee87dc8cbf37743ef407996ce01e232ccb671b8d190653f80788c5b34543bb445d88ba33ba05ac0b519d918a605a8cee801702d400546158c821e02302c6410f4d17163208cea8ae315c43ba45ad8ae2214a078c0f10ee9036e31780da82bb2c440ae449d8bce127213ac01504e906e60de81b88593103c33c40bf859202fa2d1c5e10c29154e4ad8aa8872b18bc1ca403f829200fa15dc2bb0b45145e20f85ac890315142e2432f865e12020c9c0c30596064c016433f867e145a077c3d501dd12264fb8a55124e1222237c18f08dd13b65098b168583219416043ab84620eaa24bc4ed1a3e154c67784971576337c18145cf9576125a160c2c1092d155607888528223173c2aa40e199ea1f44391407b822201ec0704553801633bc432430d8d1627820efc30d03be078459c42cd8d7a0b320eeca810fe2181c4b189bd0aa505360ee814c883728543a084c307a505ee59183590f561cc2010c17b08350076010801c8bdf144c1a7408b8162091404545b981420f22102c20510d115fe57689f48adb2c7c54444dd819218ec10f449d87821a9c24e43fb93ea16e460b882884f70fec26e827a8ac32f1c04083648a9724bc37244ed816a11744298ca509d914b61638561094d145e00a801312dd07de2d8856c82bb07dc0ae83be8a1f264c4c044c18cbe198a25dc74116522d12246cc3518662c8c3488bd488df072c3eb43d99c3e23a4710439787b20f1c611401d803a0a341cb43a584fa0f2208dc1ed07490196032811a884b2a14212802484a7094c13d44438d961d22212c2850da90e564018394875705fc32c43958ba624f44a643258a6a1fd2187cca50fd2152a160c30315750a2e155828b0e850ab611f805a85270c943d34291802e004454484250b35086e0e5819d0479040642080f281f7210c50a8bac81df08cc2ac84c10a59023e19683bf0906120203cc889111e305c6e240238046307c07885ef02ae1ffc047403599be0c0a011c023001a005424140238046003c00b8482806324f441f886880472a043b9807903f2008c649843d00621dcc31687e7091900c60ab85ef0ae203ec5a58c0b194a08c40588cad1556062437f872f0bae04040778cb90e5a1bfc3b980351006250c65b85c9011a15c460586fd043600c4541421b90060efc10d80010b8a18442ee40ef9006250c649843d0bde2d2c6528cad155611ac39786cb0dfa0a445438523150a) (ReplayFast.packedGroup 6 0x1b7416981b313ce1a2c1f1807e83672024303835d0c3602a41f586150706179c3e3812c80632a1401885670aca18bc4918912831f248c17b84c10ff21f5a03fca83097a257c34582bb0c2a120c28d80a880632a14491862f02c607640218d1f1816324c26985ad0c521e9455d8637141e2a0c2e987b908120cf45438e87097a00c40c7842d13b2000441f8657181e2f8c14282a9062a01fc241418f950612f43178a851246102419e87b914aa174c404804310061b2c50786070df217c436081d502e61d54155818f0d0a28dc30d8a2f0fea082431288f107d1063e17b87f9036500c654184bd14aa174c404862f031e06743298c0b1926134c2d686290f4a33d43e8800b0c6e382c4018a0f150a181c6fa8db9110a00c4216844314561d5410d83d902e607f466f820912f214d451884b509a23a646d283f685d71a9418e4209928202a422783c083b32a144918043141e181c2e9839503b20f4c41c8be305d621f20ecc5d30c5e200c3658a0f147208240ec8be28b8f204c40f85930af2130e1a686790e72182474c89e282c72a140b185670aca18bc4918c2284131a042e384c104121d22167c2cf161a130a0b1c1f9150a15140b1862f12462a1c538856d0811058e19e854502c62a1a436c89312162c22327c64f0b3d20b613583c08fff1bfc27947df8816226a383cda507f5151e6d2870687ef2f8427589a30ae623142c98579069a19e45ff85891c26297441b8d1f130d072e5ff81978cf20d320afc1970396057a0f7c011002a07ba12ac2550a8e0fda3a0c6e50aaa1d0239cceb3105913c675884f08cf33ac441646599b5e19622c9ceb90b25190e32187de8cbf197c45743fb87f619e2383c3fb1c01090e3838242827f1a2c09f43e1878a0f820cfc19f151109662b182588c3f18ec43642a58ffe0a9215ec56505790a4e30f8a80801f1ce4149400d801e0032344c0130d11002652c800883eb07d453347f393ee1fca294c529151122162be872091032aec16087208b872a1c27784bd0d1e0efa2d8c0c70b61002650880088b6329d41944597950e0a0429784bd0d1e13bc2cb45a1845a2b1a299c5b10b8610ba0eeca810fe2248c30388951122224c3ba85a10ee60772192ca85111615042d185990a66147446f832488430fac57242598842096243fc29d09de168a11dccdf1816324c2698ce904762a02136ca851246201c1368ab0896f12dc58741dd960a0774353879a8a6f082429b452d82fe14b2400ca851502181c36c82e68f1b07e4361886d12251d4606380c902651a4e2b385650f25118e34985ea85d3118c174474d8322103a396c79b0b69121659184848b6b16d44b1467f8e9a1d44396418183020c3a12cc2bf04b111a60618800824b0114092416799ea1f440b3446788d2119c3c6460d8c1a19fa43ec309101521ee60380d1118e1eda43cc845076d21de3658a41100a0892392c3d90e4a1ff43a24265885a1a2c13283c090df382c32a89a28e6b2ffc39a436f8c0e0dba0f0cc1f0972078211dcc0b0475212612288488e67180434886608d7f26fc35f457587d602a211dc57504761cca436c0c9173521ae12484dc8cff180433f897a8be31b2c50a87488b5f2a142d785f090d3283c18b483384ce2ada299c541012614ca3f4c249030a087a2bac7330fd215d4649883290cb20e4039485d8c1e1f143db485199be0c0a362cb1b119a23241924671885a20d2316cb2b049225aa218ce0b0caa10c2256c17f095a00943ac45f18c361fd211dcc3518662c8c348863e80b708ec02d8a928b1b17ec2f8426d84da2a12242c359076104fe26383c0800f19c4003813e82ef1b744e28176883309dc20c866a82ef05dc36e447f83f6121423f86c48b0f05b41e445819c26006441b418d8b0e16346fa86550b0103c60788ce9181633f45eb862d031a21423f7c5a30f3f092405e87ee8d370e041c84699816a1bc222bcc3518661cc434c869a80730c4c01c4125824a0e7208fc11f0f3e0f22180c047024a115a17ec30105fa040a08fc11f16c90af606382bc8997132c280485b849e1cba42bc42d021921566528c0b192602cc0e0403980720ba2121c713048625aa232c45b08ca112a3c9c88b0f251cd675887348383249452581c08aff15fc6ff46d994261bac25d4237846e1b62166cc1f1816268c3e58e131bfe15fc3ec82cc83c30d6416641c198162494239860503c2070439848539b4a3092428c7310c09213e59383ad13de227441745e98d9628542e988030bd121361ff83b69093025c33883e516261d9c08e879c8d371a6c34e47618b961d82187c5ad061d1276374849c907b20f454448478f922a92221ca0d0ba610b440184428bbf222c2ef483d871e25fa410ceb91041208e41f85e68fe729543f9415f9272222c0af45df948a177a39ac73510452026404893f0ed9071e2e981c6906717145eb43e194ea0f82416ceb9109d16467588590833f14bc0cf482b8a5e10741ee48238b2213c441143cd879a29d41e147f392421fcc59f48298a6a301a2efc843126a177a413ce9917fd187e3e1861e87ef0fdc4da43b1950e12f41d846db950e14bc36d4823869a15e239dc73b147506064f881809043164c7588579109e0d3240fc8cf102a182474c48139d1a204a390cda50c81161e3908e2b0b0d16067148580902b2b344654813959a))) (q (q (ReplayFast.packedGroup 6 0x190c5508da503be0fda066c70b11de11aa003ca89150a033400340f7964e00b2066c895018e1594541889311222404485886d085a06543458a870abe28ec1f1896b108a07bc2414007950a248c00340c59926302c65280b31b72337c11d88550a2a27cc5fa89a30faa2d5c7098b270b8d01a66dc857e801b2a243618a450d96031c2b28a0f054a25ac53182490c2600345448565054a2a1c29a8a450d96283c5418361144e193c208853f08f211b41a483470ab6145c1df8b11050a0f8c05f85530bb900b65438e870b8d00364ad834b0d15001e0188a890d861b2c06385651816324c2698a0f150a181c68f8a83067a0fb40038535146a28c45438e87097a12d474c800d12be25744ad8b530936126428e8c4b0f3607fc100815719be14f41f08a7507860f2c07a812d005a07fc541820114ea159419e849909362a1c25e853507da1b2c0638a770efe120c3db82770e3a055404c855b01422114013884d079100b61b7866107d61f8c0b3802d1c160e24271806a805b00b40628173024a2e3424181ad02aa199a016cc0b1926134c2d686290f4a2aec6fa85150fa233d46dc8c1f019900365448565067a001c29a8a85150e12d474c8e87146228d401883ed1506347c6058c9309a616b431486c30f4a2aec3e886cb19ea031c6dc8c1f141e181c6fa83611c1605a43b981570a2a337c0b88a8307da0cf4063856503fe080453a83c307961dcc1b08a87097a1b2c507824f047e09341248215041601a41128a4709322ccc0168033001a02fc27e894f01ee0a3c2e0815a82e305c40188a890d86159419e8a87096a0d847058df5181616b464984d30c521bc43d28d1f1576221428a86431d0e1f4467a80c71b72307c54286070036274c3ee860517ea217c41b8e130f9615cc0c68ca51446267c069890712e506365438e87151215946dc8c931a3e302c429882f128a171c6d2818c82e321dc0b8817d017e29dc0c7890f120e18d451d883f1611063e06280cd0cc105c6100856509062ccc38e849912a505a63658a0f150a181c16f8319134a20fc0ec890f0c6a2c1a0b3c93b0bfd04b62b28a830412034c13b8a77090503d65438a31146a1b2c50786071506093c11f8249042a1eec56d80690f821dfc4be84050cc220e435089a70bee1db414c40cd994a21544258df5181616b426986290de21e9455d88850c8636e454187e309f61a3460f8df5150a20dc70987cb0ae623142c98579069a19e45ff8589128a0c9c47a882f15220d640b34069941e172c0f4873f120e09444b94007951200c454183ed067a302c2d68c9309a618a437886c30f4a347c55d88850fa21b2c67a80c70aca36e460f8a0f150a181c6fa8a3305e201240038a850c0e1fd436580d1118e01ac53185cb054a16a43b98422800f382c034895f12ba256c5438e870f36337c25e80f10a2a190c0ec877303fe080453a83e107860f2c0038773150612f4542860705e21fd4127824d0492085412d81e912fa0f4c3de87bb025a100404c8a470d35001e104897d16fa1e243fb8a771446052424180f5019a329442a844502aa3a644228bf50a0a209442f8269059a15cc0038905175a124c0d740079506302c48d893b1262001c6d288c50faa1df42c98e13105e15e44a281ca80d32a2454183ed067a1b0c0638565141e2a1430380e503fe080453a83e107860f2c0c78a5514b2241448780690ee62a1430382f10fea2a0c3658a0f049e08fc1268249042a096c0b481a5013205c4523854102a22dec45889ad0e0a089420286b70b96143a0b8c171096e0e420d2c773141e080c22f83d30b961eac2ee406980d225cc125823680d31dcc542860705e20cf42b28a8316fa1fe453b85d7090601a40008a870d6207bc2a681a514020d5c25f418f951203943b98a850c0e0bc436a80c70aca15a437f821b151203945418a850c0e1b5450789eb173215a437f86f707da0cf40638565040207fc53a83c307961b0c1f0877305e21fd4365824f049a092412d818f0ad21bfc3b98a83013203dc22f896716ee2c1a0c7c171148e15045bd8225055e2a1c0f987610f36063a10dc2230ff22df40f28c43055e2c1a104c565141e2a0c2e580d30ff229dc51185d7019a1bfc422874304a225d20f4c1f30ec2063a0ecc6cb018e283c152896b05be09240ea897d0f761dc41a585e683ab17943ff80d2835f040c1c585d5108a28ea0b8c39107160ebc422817112fa2ad40f4812c82e3172c0b8897481cb2a1430386d515121b0c36580c70aca283c152896b049206bc48780e50ee207541a585e681cb2a1430382f10d96031c12d81d90dfe13cc07241d98bca0f4c4a882df150d06be542860705e21b5454485690dfe13cc0f28b07035d075654481af855e2a1c60782a8806300c454441779bea2a1459381af02c736e4427412b8ebe1cf2018ca0f150a1b2c01886eb0fe205ac3178923047220243f982f706de16d4345840b0782279c263870f0dba05dc3014031950a00c42b385650c5e248c61140318062058c4018a8503b204ac5438891085a06cc2e6868b05d6102a0d9c42d150612f4404862f10061b2c50786070d821cf43a481d502e61d540c786850366186c4f380a90c2a1a2a095c771025507665428031112a224454385d300ff2a0c25e8239085a18bc40186cb141e181c39e874903aa05cc0c786850d06) (ReplayFast.packedGroup 6 0xbc67a87a5157622145438e87018a055c28a8cdf019a22544458e0b0c8622dc0488535146a28c444f84b51c423a644d18b57005a2ffc593881f1c26164c034857917ea0d3430286fb0cf1024674380071c6a347c6058c9309a616b4314802f0f4a2aec6fa8a89018a055c28a86f1110a2a14066888b1c16190c45b8cdf19ea1f446dc8031183e2a0c08e8d1f0062307c0038e350fa200bc67a8a891816324c26980c502ae16b431487a5157637d428a8cdf150a03344458e0b1d0e1bc44428643116e04240b980911d0e001c71a8d1f1816324c26985ad0c5200bc3d28abb1bea2a2406281570a2a1bc44428a85019a222c7058643116e224c448842d19be2a0c67a87d10062307c124855f10aa17445fa826502e102464498891085a1dcc5418a87097a248c30380911a3e2a246058c9309a6055c66f8e0b021205cc0ff8a83150e12f46fa8a85041e2cac37181cd0666268c5ab802d164e384c0348bf50c0a07046198b230fba038c07380d08123288c582878b05361f6c0a482d70122288c542888b1c16224c544889502ce1f443658923141e181c6fa8a5511fa24240928a0f01a61eac511842d015d04960928ab5029614145628872812315a40ca895d0d161e6c30a81f707de02441e980050371047671089a316ae00b45938e1300d22fd4302848d106e36944f94109992637d45428c0b194a21545fa80691c261f2c5ab802d164e0eb470f8e2113de20bc479863f0fb2214a066ca89018a302c64984d302ae1dcc54385ad0c521bc401787a51a3e2aec4428cf5000e059c3e886cb150a38d40188a0f0c0e04243a88a450f26210c0358af7126a1c9c31e8a55040a1754345814b06c2133443d87b70e760a7c29a80cd06f612d2084ca89018a337c68f8c0b1926134c2d68629005e1e9455d8df502ae145474386f1110a33d400387d11c6a36e40188c1f1506382c32188b7031e2a140b48a350a6a347c01880071c6a248c3e8802f19ea302c64984d30b5a18a43d28abb0de2221454480c502ae382c066817304923a1c6fa85150c8622dc66f8a8302ce307c507860702b622a42eb8a2301fe08cc09286350c721a2c32b879b04ca10b418e814903362a1c25e841104aa11bc238808d07ca0474084419b82e22fd4302873108ae21920c7ce2113462d5c0168b271c2601a45fa8605091a20dc6d289f282e337d40348e130f962d5c0168da502ed04967438a871512307c5418c0b01a61984092851111ea268c5ab802d102a2c9c2c98e130af201a41a68bf50cf218145ff8e99082212120b4c0311a3e001c71a8a8512461f440178cf51816324c26985ad0c521e9455d86f1110a2a2406281571c1603341248e871bea145432188b70ee6307c30387f505e2056c51181e516fa267c0698c4312e618e441f89030d1610b42b4415b82e6382c5448cdf1816324c269815703fe2a0c54384bd150a248c71a8df51a3e03241078b2b122e1b8c0e683f90666268c5ab802d164e384c0348bf50c0a070459187dd01c603461e48ab505120e32066ce871bea145432188b719be307c542885517ea01a470987cb16ae00b45938e1f1c420c9c476882502b503165438c0b0b5a324c26986290de200bc3d28d1f1576221467a87d1000e38d45448031183e2a1430380c5112a222c5388e0b0a8214f429c8e9915062a1c25e8e87150a248c5448c0b1926134c6fa8d1f19be05a44bc824902e62f5c4b5825f10e2137428a80c304660cec3218b3307d622dc58d85350152074c0ef84cf134618140b840c5950e302c2d68c9309a618a4378802f0f4a347c55d888519ea1f440038e35151200c460f80c50a6a2c6c4af8411083e107474c83610c5a382c0b440c58d962a1430380c51c161d4452280d104ad03165428607000e248c1788e87150e302c2d68c9309a618a4378802f0f4a347c55d888519ea1f4471a8031183e37d466f80f10a2a190c45b80cd019225ac124815b0972007c1998da50189033674380071c6a37d460585ad1926134c31486f1005e1e9468f8abb110a00c460f8a850c0e248c1788cf519be03c428a8643116e25e451987f515062a1c25e81670fa236e45448913122e29541fc8931019a063c74380071c6a37d460585ad1926134c31486f1005e1e9468f8abb110a00c460f8cf501e2145432188b70fa22a144918db90c0e092456081d5194a215416683b916ae01a40168e13075a2c9c41788f506b2214a0c7c96b04be030c59981551d32056c0b988710ff20cec582866107d60524550851104ce028c6d282d7037a0ccc0828bd507ed06362e885e682e32d5c5fa802d00d21e520b4cc93181632940598e87150e37d45428cdf0476215428a8bf50c8601a445b8e130f962d5c0168bff164e207c70f8e2113de164c479857902bb2ea40cb415b983e324c0788db91bea2a145418c0b194a215416683b916ae01a40168e13075a20bc6d2877c82ab2a2454380c316660a442cd8b1103b6116c20a402f800e059c3e88a85124636e45448c0b0b5a324c26986290062307c3038df51a3e2a0c0fc82450e3e187c12f87510186382c2a28a871d0e12f45388b330ada1a1c23b83410b32337c2508b1b0b3e245c3fa8a3305e2329452a8b1103b6057403683030a5624c4066802f0166066c4388e9904e62aec4408253047616f459087f90676144428a8b0507d6)) (q (ReplayFast.packedGroup 6 0x278437f85a119be01f4160830301062aec09880e7150613bc54380a3097a20fc40c828500bd039e67a8095108a0abc1c6880b026e2ad434b812e81a318e431a868b141e2b3a04aca85098e382c5448df51816303c40c839101be22a46d2811b0eae388432082d1037607f43b480e680bb039431c86350d1603245448a83000e00c42778a870146015c2b28e350ab215742b387d10d96382c1fa84bd150a248c3e98c0b0b5a324c2698629183e283c3038df51a3e1fd45178a3305e21bbc09580d1150a248c519812b0dde28bc30387f50c7218d434580c90ab215743658a8309de2a1c05183f5097a283c11f805d041a08642ac855d15062a1c25e83f30a2e0514347879b012a0d3c01e81b10a06141c157838113560e4404681fa80bb16642d180930f0e056c1578c0f13560e4402e88f3075e2c3c2898a6b0a0205b41c040d180be33d42e787a51576054c31c86350d1603245418a87097a3a1c5448a0f1a3e0fcc0bc85170f36175c04a8cdf055e1fe407880d11b4a0a0c03c8bf50ed20b6c0fe80e682a716642d180930f0e0304081802700c605a415789e1181e1bfc0a9839101be1684177816282d318e431a868b085a15a20b1c587161d039e3bb89a3116e20dc07340e39c26038a02fc0c907ea2a1c2a2809717721d9c02f80c9150e0fcc0bc81450f3616841a782af08fe26aa02fc59906ce037c02f884507920dc44d5415b848a093c542860705e218e431a868b0d961e6c21685e705d6179412d83d282572a0c54384bd10fe105422d851681cb2a24541800709de2a1c05180570aca159c5428923122502de5418a87097a21fc28b814508c9028e0ff82010b45015e3658a87150a2a240038923150613bc507860700ae2254449889114e210b452385410a8a0494051853516362d4c20f841d1666303c3168b2b04be03945b040a39a3e302c64984d30b5a2a245438a8500ae225453885450b9e1f447058e87000e181c6fa8d1f1816324c26985ad0c522a2444a8a710a8a1e9455d8cf50a823a6429e8a471126224421686cb150612f42778a0f014610b4063890b12d606542af40a39c6a028c2af825f0b462ccc1f981790a2e2c6c66f840b0a5625e40fb844f1b4a2f5c05486410ed206dc0ef864313461d0c45b8b5703d62ffc10380b6824b242431c830c823b20d418b825d0bce075c33140b7903e2082051c8630ba204d202bc00700622a1c5428a8912462a0c2778a0f0c0e015c05180b70a6a2c6c4af841f083a2ccc316859916560f9c12f8a71049e291c607848101ca18e407b4109885a179c43440f7907e218c2ee40e58d96283c12781d5044a1dec330825d106a20fc21640b7950a181c0188a89000e248c1788a33145e1fd40518d1f1816324c26985ad0c52283c02b87a51576173c67a87d10d96382c7438a87150613bc3e98c1f1bea337c078807901ee032431a863912d61a2c127824901ca329442a8e3517ea19642758643116e042468f80f115062a1c25e8a89141e37d45428c0b07e6145c0a2879b012a0d3c31289cb090e369439882db104a1ddc61289a3106e02da084c59914e2291c6078261107e19c207bca0f000e2a143038a8912461fd451982f101462a0c54384bd01ee291c5798109150a181c018800712460bc45078057150e07644ad80e48213245c489886710c2303c4af89d90576157c4b5825f16562c440a2887104e60d3c3fc82670c16205a07bc6cb15062a1c25e84ef15120aa4538891706820d0c2cc886710c22ccc58885c30a2e0514224887104e61fe419d8267160a034c21983eb07a60edc3d080a9036e1b7a05bc83116ae03da051ca83150e12f454289230a82193c43f84111466145c0a2845b0891015e1fa8a83150e12f45428a891246181c1228545012e187c02b817903ea107c0a2887116362e5c2cf82730ff20a143fa82f10602099c069843308920f4c55a87a90c4621141c64057816e2fca017c16f1611001e5448c930062283c54286071a3e2a0c0038e3512461b2c3e8802f0ace2b64349816f1c1636945438e87097a047444a8891085a065458480cb13ca157c4ae868b0f3603a430a842f03ee0fbc66f810919ea151404b88a30f4e178c1c585350a4e015c109821d035600fc09587a30f31015e3b3864517722ad402f8137100e0f241d982850d6a0ed4051817300ad042660585ad09a618a43788723157622146dc8c1f1bea2a14541897917ae14544f98643116e03345fa860506b2123447a8108823b2a0c0038a89005e159c542816f150e12f46d286931c162b642ac855d02ce1b2c4918e350062307c50786071a3e244c3d98a6d01921a2c5838569107e131c32b86ff050a168408e8cf5048a1d9c5dc82290ff2310c4be8125150e10445d387a90dea11e422684490a6a2f6a092c9a50c4a1ea423f87e6823b337c5418a87097a3a1c3e88a89181616b464984d30c521bc45078a850c0e37d43918abb110a03c428a8643116e03345fa80d10c0a215451a8a31186a30cc39b835b0d3d042641b89a301cf384c5ab80e3964e02ba068ca871506302c66f8605186a2c8c1ac87310c9210041418b050792104423a40cd9bea01a470987cb16ae02bc062c177033a058a057c813103e164c26182dc8123172c16a8974805f001c0b387d11c6a2a2460585ad1926134c31486f10062307c6fa8a851a3e) (ReplayFast.packedGroup 6 0x5cc5438a7117f6157420e8b2b0b422124462859301c60d3433c8bff1d0d03965ff85930cf20d34071c57914be0b72068c337105503167438a870caa382c21880e28183257c54481f917f502760d0834e80c7018c543407d8eee1f52031ce87015d017e20e8341057500fe54480c3017a2ccc58d853505e22c1441987f480632a242b88bd2801737d40348e130f962d5c062802c800f002c5448a850d26001a015c09709ee189c27c400780162a144458a89000e1fc4375802b007e1dcc0fc8a4515ee0a4c42e804d12b6131c3c7803107a500fe0058a851116001c54487f115ee01344ad8a870ce621045228607150612f455486f5050a11e401f880e809b05ac491879b0b6a2cd2018ca8511161fcc49187f10c0e1d3c2db814d133e17ac34a80310b5e296449b89188057002c542888b12462a2400387f1141e017c3b981f9052605ac5228af710ba00ac026405f950a248c005800702d62bdc015816b15ee2a1c4918a890fe21bac50786071506279c59884bd121e16d44b18b3502021c543398285007e2c12026c9230fe2181c598890f0b6a034c4438b34806316dc0a6899f08c5002e544800b0ace001c54289230dd600c400585650ace2a1449186351126244a018c56912ba00ae4ad872d0d15002e5428923000e1bac507816b0016224c031400b95062a1c04e804d013a07e460585ad19be02d407087d119ea002c68f8abb0afa001c3f88a850c0e1dcc3e6807d146214d40188a83150e1fcc4918e0b183e37d431a89b70b1a17d406980991b4a0fac32983d305421b4432081fd00be0fd401580110145017e7438e0b141e302c6dc816717c213ac4d185730182384c41b89f302ae0604388871b117a115c3da404d809a028c277404d800e05ac3f88a850c0e1dcc49186eb141e1ba409f8b35107e310c4be84af00bd00ae0ff8483165600ac0268215020503067438a870b1200b440a8b270b2638d42bc833d069a12d44138678816f0d341038678813b001c54286eb141e01f429a8b1b12be279c3658a870822107420f8b2b013a0c8c24e883f181e14c41a187e90485027649187f10c0e0f9c3b886350b1a1fa406987150e1e1d1404ac3bb095d01f65428607000e1fc45828a0f0dd6017402f4063824a16d4205405f92461c6438b89e70806258a02eca851246181c44987f505e21fc4303877100ae1aac3e1879080af248c31a83a3039100fe29a8a870c9e104401ec459089900563078009150a222c507880b11b2235c46188bf0dfa1bdc34580f2800f2a0c54384bd150a00c45448007124613bc507860707ea028c00a888b007a159c2b2803f150a222c54486cb148a2d844688b36807f00fc542888b0c0e107c0a28b37118203f4603403f8b4602dc1f3879f017a024c08185d5007e222c4608b36807f301c51a86cb001219cc2168b7501a227943a187fd0a960d742d7403d950a222c5448607013625ac12f80c9018e2ccc48b8b1b118220a200aca831512001c01884ef150e028c1fa84bd150a248c50786070d96015c2b3803d112a224c448842d024a279401f805d0a6a28d45188015112622442168a8907ea2a0c54384bd12460fcc0bc841f0a2e0514347840b088e09cc13e809d00be084c3f183c9008e2a8c1ce40158b4600543cf80bd01261e1c53e8103004e018c2ea872f01061d0c402835d0d3e0bdc33187f907d602540d38bb103c60e9202ec03f141e2a1401e889315122a0c003803109de2a1c05180570ace224421689e5024a225436583f5097a248c30380c1007e283c01e8a85112622442168125151222545418007006213bc54380a300ae159471a85590aba159c3e88e0b097a3a1c49187d3181616b464984d30c52307c3038df51a3e0fcc0bc8517028a102c139807d083e05e454184ef01460fd42a280970286037c180811f0792084c082805d183901f667a85cf0f4a2aec02f833b19be0fac6d28979015219045eb81b703be07f43b48855116e268c5fa8b570eee01f2060c5a3002a1e7c05e80930f0e29f4081802700c617543a180c10422020c04a868b0c2a069c0f183c9051a09f43798bb08183175c3fc833b0e660fac2e480a8816f1044192409b95121b2c5228b610d8a234c4af8411185d025621685688107159c54384bd028e27841e4895f051a09f43798aa7071901f60df80ae80bf2a1c541844f183901762ea8614807f2a1401e889311222a24541800709de2a1c05180570ace1b2c507824f049206545ba403d95122a0c003803109de2a1c05180570aca38d42ac855d0ace1b2c1fa8e87150a248c3e98c0b0b5a324c2698629183e283c3038d1f01ca032431a86390d16017429a80b700be00c4544800700ba14d405b8a85146228d407286390c6a1a2c54184ef150e028c02b85651c6a15642ae856707ea12f474389230fa6302c2d68c9309a618a460f86071a3e091411f8219041a092467a85cf0f4a329455d803f0c7218d43458a83150e12f41f9841f0a2e0514347879b088e026c01e81b1050a09f40a08819079203b442286e6807f16642d18093007e20fc04a403f8492091412786390c6a1a2c06486cb141e2a0c3cd842d0bce0c744f485e50e5e1d143c1803f10ee042c1ae81f080bf017c31c86350d162a245418a87097a0fcc347879b050a195a02fc5990b461e7c049878701823294013806301a2)))) (q (q (ReplayFast.packedGroup 6 0xaf405183dd0d9e248c079402f926a03ea00ec007150e003c3948360801f2a24543801d000e003c543852f15060a043748043183e1f4468f8c0b19be00bc5eb805312be256c060868b0bce33d42fd8afb12f2060425e80a102f5014e54387290a5e059c37586cb141a302c228878f14be29542728cf512f2060461a8c330fba22f43488a3f0b161d74336402f981616b466f80b50d32003c0038a870e523a642978a8305023a1c3748db902d61fc432a8e0b1a3e12f434780e91c6a00bc4af895b01821a2c2b580a10bce1e6c07085fb02922bec40d8abb1b4a29e43e28885129627cc3e7807f10de22dc5ab8bff103e164c071834d0cf23aac329898f0b6e14ec332402f801e2a1c0038a83050214bc25e868f01d238d460585ad19be02d434c87291d323a1c3748db902d619547058d1f08a213a46d28a5f0e361c644f984e501c22aec442894b00fe22dc02987f10c0e248c2058963160a00bc3cd40539bee1af44378b57005a2ffc593881f1c26164c41b80e30032006c05b40318f8a25f441c83b6805f22ac32b400f9512003c00e8a86804f038c3ce8196803b283454184ef0146001c297805f097a0a041fa832d00861a3c2e187ef16560f9c0498075005e297c2ae801d12be256c2b5842d032a020c2af8026803b2a0c27780a3065a01d456e809307ce0fd4077856916121bfc41f85a1181e00741c8885914a60d4418882fb060a00e42c3402f8d96283454184ef014614bc196805316a6147c1278c0f10c60712007c007150e14bc54184bd05022834077832d1816324c2698043183e1f4468f8cdf001e2f5c011823b0b8a25e40598c3518660d6467a8ca5024e025c2a28bfb09ca05cc0ac841d14be157459580cb0d5e1cdc147839904f20e6c23e809c801f001c54387291d3214bc54184bd050236e460585ad1926134c31486551c16347c66f830311022aec4a5807f1d0e1a3c0748e35116e003c61a8c330fba12343488653118a164c071834d0cf22ffc5ab886f0f9e36944f9400f800e1f440218c1f150e337c68f8c0b0b5a324c269862906062aec5418281097a14bc347857b011a36e44a58a0d150603bc1968d1f181614540398df717ea003c67a81f90182114c04b854500622fec52f855d083a00bc19a8b2b1b4a22442d089f30f66216419087ce811b21bc7438e0b0caa22046dc894b00fe1ca474c88b716ae2ffc046881f07fe164c071834d0cf21ce43ce89e300322c9c70980f7183e324c605857b1a3e2fd40f0800f194a039c67a40f790be151c6d282f2811b1ca474c8a0d1b720cb432a8e0b17fe207c2c980e3069a19e439c8ba90ca6278c046839f0036172c593828f1c26151467a81c117ea217c2a38da505e503a636580070e5214bc506832d1506159422980c7065216c416183e704020cfc12f82df16a60a94316843516c22db441f8b07085a2dd447d890f023901fe6dc865f1b4a27ca039cdb910be1c1a029ca89065a13bc12f80f680872a1c074807f0fe218bc0038a830bd204445448053065a017c297810114be01cc3458b5307ce010c2fd81ff0146061447c85e108421972039ca8301d2001c543807f15121fc4088816b057a1f7c07e893d0e52283436588030ba62dbc41c807310e90406003807f15122a1c088816b150603a415e87df065a18bc228839712be0db40e140e981d201fa039c30b00e503f6196862f150618344aa83a101e70adc1b640e9941a1b2c40186eb05a60e540e3407f800e2a0c54380e914be2a2419680f30492097c03f84ef01ef028c0cf407f927a283468f80e914be001c60585ad1926134c3148a8910a22aec543852f09ca173c3e88cf501e6337c4bc8bd700f22a0c0b981031c6a1ca474c8a55101218bc32a8e0b0d96200c58b826b072a174c74380f7000e2a241968239036601fa07bcdf703fa145445b886f16ae2ffc40f859301c60d3433c81230ca603f437040f39512297c29784e5065a2a0c2098729097a0a043178a0f0d96200c08083f509de03cc051819f14e202f456e809300ea097c523853d0a7212046078435047e2ef433d89ad14d619a433a8845106a144c39f8b7907261bfc11e850106a213cc27f813a81d32a24317800715060e5c49e8e87150e12f41408c0b0b5a324c26986290de219547058d1f065a14bc34780f7049205cc0818e350bda03a46d286471bee0db42a485f3086a0e8435c8cdf0c1a1fe41818ba917aa2aec32081fd116e1ca474c88c50b26038c1a6867917fe2d5c43784eb17c236e402f83f509de014c2d182ed1656024c08784c481ef001c5418a87050212f4297868f065a18bc1cb893d141a061c0c486cb10060e542e986fd0e521cfc08d82bd00be13bc2d180e909062cac082807504ea03dc34581470bde26aa08dc6ff0dfa174c1ca893d141a2a0c25e88090c5e0b4c58b826b105a08f41b182510bce17ec08280fd12fa00cc3fb84a2820b200c19683e70c2212043514101927a283452a88090c5e062436588030ba62c5c08083630e7d040e1248565018e0ca4359825f03fe29d2080ca0d0ba603f6401826f01ba1dc430887bf05ca19f2079c8030a5e0cb45418b530c42028c24083e304fd03c674386551c160fec4378b5717fe00b44678b270b26384c2bc8547069a0bcc3d8867881db268c072c8c516ae0392073ce99150603bc2a2832d03f2) (q (ReplayFast.packedGroup 6 0x2fc41d38b05086a181c2fd83070d8e0dd41cf800308c2144c1db83e3135a0ad459a405d8ee6001c54384170dd6283c29186cb15021fc454289230c0e077403182e6809f2a1c014804f0052001c5438797150a248c5408607082e167c0ee82f10fe22c1454184ab146605241a786a700ba28bc3fa86cb142a1ba41e0851900020ac441f8343032219ac2d284df08b62cec4d28a410dd61224400867f0f4211ea02cc97d07a6180440d40559502283c36587f1150a0174491860700c6016454087f1150a181c58286a7124615045238b7b14422df402a872d0bcd018649188910e5a102a02cc95b009901565428891055e28ba027caf3000e105c027853516b1013e3748a1515e61b2c003863115021fc4542805d0c0e2c14353840b078228bc158883f16f500a654084e1009e2bcc01480070ac62a0c543805f09de021c0038a810ac605fc5438417150600a415f84a9009e13bc0518871046608b40a8853d16721fe41fa84b10eb23a1c60585ad19be02d418783030d321f442a28cf512f2041c2be8d1f17ae01e450785411d322bcc29c8a470fa6329464980b31c162a146fa80551246181c01281fd183e2d6414281c10a6a10e41e78bf5100e3aa444888930cb22c3c21684eb134615cc4628059078a38d46d280b680b329ec09482f70c7213742f3868b049e21a202ac8030c5e1b2c0038563150a248c3038025050a01544ad82b3147a109424d83530f761dfc06940558d96200c531861100e62dd4216868b0239013e0038563150e013c1968618809f001c5438417150600a402f8a810ac62a1449184ef09061dd40504029950213840144033845601a2014c04f0a8214f4541803301de001c0bf832d0ac612c454384170a5e0a045f883a706fa024410085a5078e19ac09c84d502c213d404280590ac20f440a8822d047e03fc06181db08c20dfc1ba83850dda0c1c014808100aa0182048c007065a18c2027c033000e0cb42b18619150d00ce54084e1000e05fc54280bd142a1b2c5408563150612c40278a470a822a1c20b80a70ee608040ff85a5078e19ac13b827d09062cac1f1803303262b942ea80a9013218d43458b7b0cf620fc3cd842d063a2ed4048874281332a145188a351506001c2b1817f082e08040ff85a50cd609dc241803315ca175459580ff07c62bcc29e8539124602644ae89db13ba102c56f898b11c61ff456d840505e9026654180070ac605fc20b8a85040207fc2d2866b04ee120c0198ae50baa064c1f18b2b050a1dcc2a08af30a7a14e45238607124628543658b7b108a20fc06589df0dee10b41f78adf0816129447180f5025a202c04c875a819719ec365866d146228d40b38607124628542af898b0e860a2c53b87fd0a6e0d5417b829907a6186c350832a8153001c0bf8a81150a181c4918a150d96158c54184b1084a0a8c054889111261f1409a842d10720f7a053c04f0a82291c003817f017a28543658a810ac6029c31a863909ba1a2c1278b7b107e0422053c0071502158c54280bd009e2a1c20b8b1b0a6a05fc43882330ff23a1c2a08e9915e614f429c81671c16302c2d68cdf016a0c3c18186990fa233d44bc81070afa1c846fa8d1f17ae14543218607124628546528c9301662a0c258833b05ee034c1f580a903be268c2b980cb13a2276c4ee892b01b6144460f88c503822fd40348e130b122ffc2788579069a164475689e3164e38d416388e3018e14b4053821e81972a045428607160a15045238a150d962dec336867b107e0a9c5be83d30ede099c21387030d76153428640c18eea1092048c1e31021013e0b3800702fe2a045428607124628543658563150612c4543841701221dcc10081ff0b4a0f1c335828504ee120c59583e300662b942ea80c1112a1424212880b146a28c402786350d16195c216879b16ea09943a1831d0ffa2a843b1861b0d421f94171404f867a225444d85d51506001c0c98033150e105c0b3817f0c0e248c50a86cb0ac612c423b891713b6277c1fc8931009e157c3a187fd14ee14dc30d82f70ec61f8c25183b10775030654180071502158c0bf8417150a08040ff85a50cd609dc241803315ca17541f1828509620f1c3b9860712461b2c40e8535079e10fc4488893035210b45ba868b04ca1fe4031878b04da119c1dd4091800e2a1c20b8a85150205fc3038923142a1b2c2b18a83096221c453882a90b3e14843ba87f906860f3c2128a3305e21fd458283c702920fcc28b844908b6030431c84dd0f36093c59d883f139602441e983fd16d5030654289231502181c3fa82f102ce28540038477122e0bdc0698a5513b6277c4988267187e24b41e987a111d502f60038a810ac613840fc82450e3e097c061842908aa001c5408563048a097c38f80c3085207e40bf88710ff211042a28a150d962a0c2588a851246181c17b83450b3e0bc43fa80d3181a1e3451982670f461ea40aa89db13be1b2205bcb5700fa1cd2050c0070ac62a0c15f8417095a167c519409d82222cd2046c74108b9001e0038a808107248c445891680eb16f43a34073941e215a00ecb570039001e270800680c7053429b874280a71a5c1ce4043840202f410f401d8b1e018a007ca870d96283c522836106be289a003c00f1512001c1968af715062a1c297801d12be25744ad868b0a461e6c1f18379005e) (ReplayFast.packedGroup 6 0x29143b984830f6e00043d6403d807a012a024ca891506012402b804900a62a1a02bc231007612c40bf809f15a205fc258803b04620f5c2b180b110e201ec0ff82010b4a03aa029c83d1512158c196859d15060f5c255852f0a461aa41238959148e07fc10084830bd21b2c2d2893301620dfc02986da80932a1c54485631506016c2a8804903f20eac05c87848093016c5418a890aa212ac0bf8563107a08c45428059016221c437b89df0dfa277402b8201078e0124142865702de0f0202dc6eb00b305fc541803b046212ac5448563016203fc14b8871049a157c0ff82010baa0f1c2d287e115c6166413b8b8f18960f6c1b940579126224420b84ab0ac61544118803b02fe17e450985d9040216941e3804904ee120c57183e30baa177202aca890a8214d432784b50682120a029c0ab108e2a5a012c5d9004901463758a0f059d013e2b38a88809b18cc1fd404b87b216fc368404586d2216c54b40438dfe1de2020cd1f17ae337c4bc403f948a1b2c307885d16c2033a01ec6bf0e4900a63fe8616804b25a411040158846169a007c0d10a9d00363658a131006062449e80dd04de18443b887bc800f02c4544896b033e05d45b040059c1619543ca4003800e000c2b18a8880072a240028a870a5e2a0c0038a81001e000c006801515ee19cc2168281082e12ac22682bf141e1b2c52284ef0b2e256442e8087052a0ef409a83b70f3614ca00ac00715060014543800f082e0a0429784ab145a103c3a687810672149401e400f80062a045438005005e000c57b8a830502001c255868b001d003600280070eca2a1a002ca89001a2a140018007150611a4124818b0ac61d4418f899904be16ec24185a5000a2a1a006ca85001a248c5418007057e283c2b18a810c0e000c0bf84ef04b200940068a83000e13bc0bf8a8512460afc2b18a810c0e000c445801500062a1406380070ac62a0c15f83f1111605fc491860703f2085c38f87ed055a08cc31d87eb150e105c25684a109520a145358adb00b610ec206880a802b29143658af7150e12b400282851466120c51a8a31054a005453140259116291433984e115ee00242168a87095a00141428a330906202c27383cf146a28c446b88d9117e093c26e896b010622ec0038a87082e05fc54184b10ac61b4c0ed8b2b044e1b3403687f90896034c1db400d950a000c3a88843141e001c2b18a81150605fc0128a850006222c5418007058e05fc2b18a851502000c491806b063e2a1c05f8005082e19ac241800d146500963c98923111601ac18f802f126a277c4ed89170baa172c31e86350306291436585df0dea0c2c1e982eb05560f043a28001049e15ba010cdb9129601fa002c00708322a0a001ca89000e2a0c5408029071e158c0c580210fe22a1c20b84ab141a0924021803f0ee607fc2d282c9078e05ac26484d9009a10dc196852f050219ac2918529148e15ac5f883a7000a14bc1968a83000616dc01286c70c5e2c74064879b086a000432d84830096014a002c05112b6276c3cd8005086a17ec1b28647060e1b1c04e83d507de0ddc1cc80450241001654182810a5e0cb45408007086e136426485a509561fc440d80410f9225f40028beb0916123c042856107aa068c0cc8055009d00fe0148a81071e001c2b18a87082e00844cc86a9000e062c2b1886b15021fc454289230c0e034c17b816b00c200fa02ac43b04c50136540816b0ee6001c2b18417150628343f88a851246181c335829300c20a1413b880b09060f8c026405195021c344758058804b14bc1968a83000616dc363839b086a2b2c1b64021800e00a4540838f0ac62a0c01285390a7a2bcc543802108d20144162808680a3001c541846901de0a0429784170962062c2b187590cd6013c0e78051045a120c0e881cd04e201941e44021800e2a04014838f0ac6062c54184b1150e2a144918607049211a412f8055058a16942418021028a21ac438833b07d606dc0d64055800e158c124825f150611a43038923082e12c40c587590cd609dc241802110d621c458d81b5067614d42ba404f800e132454187fb0b0900965408029000e2a0c258838f0316158c543802505960b14241886b0f2e2a144918607133221c431681db067605141f581b7035900960038a8100522a1c20b8523000e2a0c258818b0eb2158c20b8a851246181c0128277009e11a4241404f950a167c54280c1094d00a600385630052001c5418a87082e12ac02780550a6a015c5238af30a82018c21b828117e20e9c2a08af3148e2a0c003820103fe16943758a0f0ee62a043f884bb00ba00c440d8435060e1b1c1ba819308c1015e014804f00aa2a1c00384170a4614d45418007082e2a0410081ff0b4a283c3b987f1150a248c30381dd052620741a085990f0219ac1428057101500c6365803080bb2a1c5418007040207fc2d28a0f0ee6105c335805d0f01018e5418007150e105c540820103fe16943758a0f0ee61b2c3f88a851246181c149806300ba120c3c0866b050a05ac03080571015017654086071506001c54384ab0d9609dc2268ba70aae1f1443c405787c60136026860712461fc402b858d05b20c241f58bc915c901363458657009901565418007150e12ac20b8a81040207fc2d286eb141e1dcc36587f1048201745238af30a82141402a84370502))) (q (q (ReplayFast.packedGroup 6 0x6e27780a2801f02c4027832f001d005637585690dd205bc3454013802e170a005ca890a8a07e453883410856002a000c001150a20f45078189030e1bf43ef400b951207e42a2854f068629c2004c189127a09ba000c00115122a14349800a80032a140058a8300022a1c00a8013016200bc035863d0b9629143658a13001208c45448af70c0e1e4c099868b14aa19343258a2702960c2c2fe82a7004a1c040be8054802b2a2411883a901622a0c25e8551007620f43398a0f0d96291401f8043002213bc1fa805f014616642d1804500ce29c41278b610bca0e1c1bc87450e5e234c1db85c9015a0ae40d381130ccd00465228673005e01ac1b088430d16179c2e58613002a1c22005c83d194a00046498c1f0b2a1b940588a83150e154411887d11a3e2a2466f80110822002c56c855d003a2f5c03a8979196e32e40f38cf503da006a00eca89001615642ae804f009220f4541800100221f447438e351c1637d460f86e5194a02345448cdf1a3e0c0c543855110fe220455d85150c8622dc6dc86cb003a32dc00f847303be29e44d18b57015e2c9c70988371b4a27ca00ece0b183e2a2466f8d1f150e154443f80b1097a00ec1188a85005233d412280970bae1bfc0be85690b32256c4ae89230f360fbc00e40299d0e38d46fa86e5194a023418188811576145432188b719261654543892517ea3694066401b848a025c2eb811702fa12440a7400b9d0e38d47058df5107a307c3728ca5011a2a0c544800119be347c1818a870aa2004443f888115761f4411883a919ea010428a8643116e01246dc8c930b2a002c5fa89250972007c239833314f2268c5ab802d164e384c41b8da513e5002e7438e351c1637d460f86e5194a02341818a87151221fc4408abb0a2a190c45b8da5001500465418a890002337c705883d183e1b9454384bd0aa200ec64987d10092347c74c86cb0052013c2ae855900221f4c27783f50b32168c0448093003a33d44bc803317ae2a4400d4011994a307c04686e506062aec70585951d0e37d471a8db91102004403a8cb7003e11cc0ef8a7903fa369445b8be109d600aa014c83d0d9601245078ca50002324c60f8595011a1b940588a83150e154411887d11a3e2a241d4849719ea03840208abb00f2337c01484ef07ea017c05185a300ce25840498689049e1cbc06a810a80671664543827d051a037c37983930a1603e200eca0f016208c412285450bb6175c54e85d50dfe051c3a186ad13c9006e652808d0dca0b041818abb00f216547438a871bea24945fa865909d600746d2807c80231b94652808d060622046dc8e991576382c7438a871bea145400e8da513e620dc00c801b040e0042014ce0b1d0e37d45428e350a2a190c45b8029006600ae74c8e0b1d0e2a1c71a84b9003e274c103833301d900a674c8e87150e38d4709880d16ae011c01640019512012c2ac855d007a2a1c5428037107a002400087f30dd6283c0288057107a1b2c0148a45048a222c0588a8307ea04f404b802b17721cbc08c874f0e96029408a87af0bfa016441d840700a5015e41e8a85006e0144507803d001200043f986eb00ad012e5428037107a0144544803d03f22a1c025841109420914000854304f61b2c50780b1075208d41178a830dd60162025c83d141e00f401b8a85001200043f986eb0ce6012c02b4051941e1bac401815f00a218ac26b866f0bf901660458a6b048a02c41fa80970ece00ac5dc81170dae1d4c53084b30995015e41e86cb00522914122888b01620fd409e809700561cbc08c874f0e9602943d785fd107616ac029c5b311a9012e50786eb0472043459a403d951200f45428693006d00f65438a830002004c5418a8900022a1c02f883d006e00240588a850fe61bac50786cb148a00a4277803f007a015c0518689049e179421a8577167a026c1e9872b123a1a72009ca890822017c277803d0146004c2cd401d9c2637d45428e350c86203445b8b57003a011e5ff8b27119e387c71089ef0b2623cc0ae80e2806f012401b804f0dd6284c4f08a8502d6256c02c40379512000401b829d15062a1c02f803d816213bc24a4037809220f436c800107ea02c454186eb0fa2347c5448e990d9606245438c1f0dca125c01b8207008e33d401e8bd719be25e201ecca50dd6062460f808d150a1b2c50987f302ce00f47438e0b1bea38d40708abb00f207f445b88c50b2615e41a6867917fe2d5c4d18da50ed1011e1fa80b1048a025c1d48bb90c3a0bf406b80d905f20b8201bc0370626011c089806f0ca2160a000c04900021bac509804f13c22a140b5895b00b1000600080b115121c7a008ce0b1bea38d428a89f30c86004445b80e48023382c6fa8a8513461f2c2c088f4800301240b58a850002013c228895b00b1000668f8049107a059c05886d9150a1fcc5448053126a03ec44585df130a012c0a5896b00ae004400040538dd6062460f85550dca173c652808d01c22aec3908a130d9600a4743816702d633d46dc8a850fe61f446fa8e351c1600f466f81fd12f222dc5eb851513462d5c0168b271c261fc437489230c0e102c02988371b4a27ca02cc6e90f362b7a02bc25f05fd014e5428dcd1b9e0cc4441861b160a1fd435587e5054101265448049082e2a1a025c16b0dd61b2c522824f16c2106c309813e8003) (ReplayFast.packedGroup 4 0x233c2c980e3069a19e439c879d13c6006400288371b4a27ca003c00d009e002c5448a87150612f4000852f05021a3c01d823107ae02c403d800f0b2e13bc52286cb000e080424185e116660a1c01c85b8801f00041188a89001a013c1d4800b150e1ca4008400d8f26002e5448a87150612f4000852f05021a3c41e8025009e295452c800b001e19dc006400f95122a1c54184bd000214bc140868f004a013c0058cf5002a324c21e87291d321954705803b04623a1c3e883d70092347c71a883d194a307c058800f0dca165403d8cdf004600d400d85cf00f236e4010894b116e36944f9801d045603c2012c01500022a1c3e8883d004a08e433b8008804b324c5448a87150612f4000852f05021a3c68f883d194a307c372859519be007c67a897917ae009400b84ef011d00967438e350002195441e8c1f0dca329404683031a3e22047058abb004222dc6dc894b15060f5c01d8231016201ec54387291d3201246d289f3003a24945fa804d10de2d5c0628bff0a8e233c17985930032009a00fc0b115120cb40fc8071048a2fec20e82fe803b007c015876b0f9d00560008a870e522a241968a83097a14bc1408049107a00540278607001e1dcc3f886eb141e12ec365801d141e257c310855b174e291c018401d93ce1c4c38c809509b5)) (q (ReplayFast.packedGroup 3 0x262c18b883f0319001e0008a8903fe080453a849e800b2a2400080bb0e3d00062708a8300022a2454380070012001425e803b04621544297828107ae0cb400b8077162217844a78a8d05d1001641e85e9000900260028a87000220f427685d314260b4c40186cb00121cfc3b8861104a2007c0b24005800a001c0008a8715060f5c544832d0e520db41bc852312be0d82002c001000e37dc41e8ca5183e02343728d1f15062a1c66f82c106062aec1eb8a89065a0dac02487d100ee2a1c3948e990caa382c7438d1f151238d400f8cf512f22f5c03c81fd116e0014543852f0502004a002ce351b7214544378b5717fe) (ReplayFast.packedGroup 2 0x5408003000200142b28a88800b1384541800101762a240028961040207fc53a849e800b2a24000833d150600040028a89107a001c152800b00122a1a005c83d1426000405d82a514e60c6c28c8a470d960fb44c583cd0ba20f9c34589a510460c5a004c95f142610441548a47181e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4089008009400008080002000000000000000008000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4089008009400008080002000000000000000008000000810200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4089008009400008080002000000000000000008000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 87, 157, 175, 183, 202, 204, 207, 219, 228, 231, 235, 242] 0x4089008009400008080002000000000000000008000000810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j7.mp hpred)
