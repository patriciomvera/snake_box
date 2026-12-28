import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e851) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c434831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744a81d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da374688cd)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5b036)) (.fork (leaf 0x1762bc558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1141d9)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10ea1b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc53837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f851) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10d1e3)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x106131) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c861) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842c851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5588f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b859)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x105169) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x10616f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x107151) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da39462865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0xda1a432825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021e42c839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x104131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xde1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7506a)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x12b826))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1762b4558a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61b435863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10e1d1)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf61ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646b899)) (.fork (leaf 0x19224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45a839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f879) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3446688d)) (.fork (leaf 0x10416f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43b869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4b837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842e859) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4d81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10317b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1722d452895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x105177) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141dd)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619431823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109151) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1b235c6a859)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c745ac42eb8302201c04d857104750b8e5ae8993038a265a16fc5590fc50b765a882db07da075c173834c85b72d441f6808d01dd0b66394872b16b215ac5b042d796a20fb404980ee85ab0e8c1d081d685a70e0c1c481da859f3ffc807425184a2396a166c2511cb10b2e1288e568593094472a42c784a2394a0ffc1ff1ad90b160ff8d6a858707fc6b442c183fe359a15fc1ff1ac908361068d5e857308346ae42ad841a356a155c20d1ab10a961068d56842308446a042a3842234fa150c2111a790a7e1088d3a8537084469c4299801634c2140c22119b109fe1108cd684fb088466a427b8442334a13cc20f196d085610a8ca684eb0854652421984323262112c219192d08266448225041231ea139c22518ed05865a4816080bb2d3402e427193c630ac4f3426f95fa18f43f6426b96c22c644708a7c84cf0c9c26b4265942a2782131c7ab17e61ea212ec7ad0e261dca12cc6ed0dde2dba12bc1e50c6a18aa128ce4f00023942124c08d010d091e5aa87750ee624ac1a585f7008e2d4211bc34d004e0d52111cb550ee62fa43b8421b995e32c4109c63f16ad084669a81e71a6d08366a98d5503031cc43998b5903022d82102cd43174a3512101cd6f1ae206a60d4875116a907fe6b081ed1ac5031e0638b5a820f348468f8cf3173e33d207ecd0901fa342a005c00b1a36342468581fd001608741108d1b020e332466c8ceb001608841078d1b020e34746808d0319e633d46738cd7046e331a0feccdd173a337a083cd0b1a1232fc5c98cc08017091c083822119b60874666821b197a0854656820303fe0814106821103fa002c806900b1879002e0058c4a83fb07f462c42118422318a106c20d18e108161028c8083ff07fc64842038426327a083c221043a083c10a821919de33c466e8cdf19b233246658cbf198232e46538c99020e08241018c7918f631d4634810b18cd041e6448c83190a041c1114247844208741078d051a0e33cc67a822d19d633646658237996e32bc5c78cb0845b33d46798cdd1732337a112c22518ca077c6334225840631a2111c6cb16a5088666781e919a10876107821b1975083e10e8221041e08241018c8b191a321463c8c7b18ea31a40818c668443086464d421d842a32a210dc21b0432084c64e421b842a32aa10ccc930006325210acca103ca328a109c1ff041e323a0ffc20503fe31fa102c20d040a31ba106c211041a3182108c2110426402c8048c3a8427002c624421183fa315a107c1ff041231f20ffc20503fe31b2102c20d040a317a106c20d041e40248038c38841f002c623420d83fa3152104c1ff040631aa0ffc20503fe3172102c2050412401c8028c368413002c622420583fa314a101c1ff18b6080c1029003200230ca102c00b1881080e0fe8c4e83ff07fc1019005200630d2101c00b188507fe62881fd969a3132005cb49187d00260048be7001507ee0048be5001507e60048be3001507c60048be1001507be0048bd50015001e0048bc1001500160028b7f000d07b60028b7d000d07a60028b7b000d000e0028b79000d00060008b770005079e0008b75000507960008b730005077e0008b71000507765a78b4b16d5076e5a68b4916d107665a58b4f16cd075e5a48b4d16c9075659a800a83a72cb400541d1945a002a0e7ca290015073647b8006839723d400341c991e6001a0e3c8f1000d07164778006838723b400341c191d6001a0dfc8e9000d06e64738006835b239400341ab914e000a0cec747000d06663a28006832f1d0c00341958e82001a0c9c73f000d064639d8006831f1ce4003418d8e6e001a0c5c735000d06263808002830f1bfc00141858ce6001a0c1c671000d05ee337800682eb19ac00341738cd2001a0b7c667000d05ae332800682d3198c00341658cc2001a0b1c6290005057e313800282bb189400141598c42001a0a9c61f000d053630e80068297186c00341498c32001a0a3c617000d051630a80068287184c00341418c1e001a09fc5e30005049e2ee8002824b1764001410d8bae000a085c5d50005040e2e9800281ff001c2e8800481d7001c2e7800481cf001c2e6800481cb001c2e5800481c7001c2e4800481c3001c2e3800481bf000c2e2800081af000c2e1800081ab000c2e0800081a7000c2df800081a3000c2de8000819b000c2dd8000818300242dc800a816700242da800a816300242d9800a815f00242d8800a815b00242d7800a815700242d5800a8153169c00440a78b020022052c5230011028e207800881430c7c002409f863a001204ac3170009023e18a800481170c44002408585be0002041c2dd0001020616d800080ff0b5c000407d858e002203dc197000901e60ca800480ef063c0024073831a0012038c18b000901be0a6800080db0514000406b82860002034c13f0001019e057800480cb02b400240638152001202fc0a70009013e0518004809b0284002404b810a000201bc081000100ce03e8000806301ec000402f80ee0002016c073000900ae0388004805301bc002402780da0012012c0670009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x151e0ef88ff0c12179228ec51d190d09f613e8d128a07140c7e945438a063f4229fc27d1a29086e10d8cb289df13bc6614043808600b41a7453d96ba231450489928a732d5c31d853796ae20643f3438b9d7e0e2c76045359bee20746fc453396c6138c285841309a914c678689bf1e1d14be04d8a1916a502561a68095069d14b63e1821f03ba14ae00281da8a5338d410e8e328a4f38147038df71bf237ac5de8de28a4b3afc4ab8ec08a4720245ac452196a203bc5ca80ec8a3f2c7c58c8b61060a11fa285cac50a162d82266c35517060d4223ccb59048608ec23e804f08dd0aee5b1842b056b142414cc4d5179a1332142c30b13cd09fe4dd89b716dd09e631e8641045b2d4407b8b8301e508865ac8657067d08765ad82b505762d6444a8b5284232d6c1498420841f2d6c1498285041b08cc11881d6840b1cbc3d041ff87be26fc5ae40fd88f22d8207dc1df0bc903265ab8afb0e221f8a005c2050a3e07fc10682151aa2084413f82790016083c10e82211a62347c6998cdd045a03ec66f8cdd1a42347c6578cb101921a845a840fb996e332c07e8cdf19ba348468f8cbf198203ec3628b5281fb33646638cd719da340407e8d1684f309e46738299020e33f213fc299020e09fc6808d19001634ca28fc2031af508166c78d8d0a3e35f41028d7e8a3f08546a682b9058a0a8e1018d78842b0a8c28f827d1a32085413f8d028a3f34bc13e8d131a12342c6968d211742347a13ec21519fe33f411682198412338a10ac20904f233a2104c27d0a3e148410a82190a3a0822290c21b1969147e2778cc48a3b320c3068c848a3339040038e428a2b39ec0028e7c8a1f3a244848e8a8a1b3d0c50d8f4089f713ec7d28ab71f4d13ee5aa8fa509f63e9a281cfcf09363f32280cfef03f63fc2140cff700123fe213fc27919da0a04277821d199109e613f8501043609e2280c4ef198d086e6578b571962086c0498b508407080c5ad44ff9cda238c737423b84762d6227cc1d9120a278227acb5715f613c638c87e289df32fc04e8cc089d307740f481da89cb230c4cd44db8be21dd226cc7250f4d132e0e081ad14c9131e5ab871916ae2bec43a87e889871fa45ab44c18e321fa225dc1cb038629a225cc181013a201411d44b796ae2bf43f244af9f12123c7c544ad8f4a06340ac81dc895729ac60f8a6c89532d4c0b781830da9129e3f08b56831b1e840c687a4894b0e641c781da8947223c39487a0894337dc6fc883516ad09161228b5884cf2d8c2838266893f2d540d384eb03c512763b78b54835306a45ad449b96162d5a244cb530dae05a4242c6e303b911de57c8a3115d1022e04581da88e313742738b6c88df121424381da88d702f405f81d688d310d421981d688cf2d744cb8c1f133105a65a986d702d21b4a169c2d3069d11964c98b5c88c7155c20d854c86f726cc1bd89a888c33e245498f8a88bf27444ea81dc88af2d8c26a8bcf099d11565ad82b703360c8a229cb590a96150411d44519bee09546fc444f92020762226c7a917de1e9a225cb610a0e134a224c9cf13920772206ca21081911166d48dbe866b1d2c19a444393662ff44d6411382262d4a21fcb63084e141c205443d93362d7221dc9b317fe26c221bc8d9136110861428b5a882f2a046118a84881f1c3c382440d912e2d0a205c4cd16c507c67dc81f11f750f9e4ff83e688132ee4142437b82de0dea203c8fd13d110164708b191351045608a8b528807077445f899a86432864190410f96a62e44087409d813a19645a943ff9dc23bd20d5c1ab03b10ff67a681ef1e9d0f867ec83e087f72d4c15b810e87e720445ac43e991aa07721f3c67d11fa27a20fcc1f91fc50f860fc8fe087b319f435d43d58e961cac19e43d3911e22641d28b58879f2a0c5b043cd8db22fbc36d43c996b22d5c40b8810876b2c641da43c38cee18aa1e0c8d313610efe3d787b316dd0eee7c484891f150ee656484cc876f252c5f98948876b23844d443b393962dba0fccfdd03f23f7a1d5c3ab16a50ec65ac8b1d10110ebe3d987ad071a0d040ee43ad96b20cfc58e8341101a063c0ee43ab8da6300436a43a991fa0db21d3ca1513610e965ad822b05050e7e50f89e4873b1e8460a87a2873725444a98b6e872b060c0ee439196aa1db460a876a871b2c4458b8b6e86ff23644a0437b839a0772125cdf7049637e21bcc17f0a1208021bac943184e25021b9c8c515f2299a143c28716b50c261848b5c86e32d8418a826a85070a0c5ad436f8d0618aa1b6ca1513d50d8e0fc8584813b027432d8b58851b2d6c15b828c86bf0a345ad435d83f20f8c2c2435b8826134a1acc329064a075a1a2c1dd0626234c4a44093812619045ae42fd865a0bf21a0c9a9037e26ba19fcb59163a202219ec1e70e1a1c1219cc17f08e90cde57e8ae2866b1cac3d04323851a2eec1434321936230944d7431f963226a218ecaf715722cfa18dcaf1161e2b9218cc86d10e62dba18bc9451846252218aca3f14820762189c955129e0772188cb5b0b2208c40dd8282861f1af45a8430d9422285c5b7430793720c1a185c9f713de2dba184c2e3132e0c1e4de81dc85ff1b045a842f78f4a0bdc5b084270a16135a16ec2db05ba0bf619581d685f7026c11d42f98e56290438242f78f5630443d242f18232046c0ed42ef8136)) (q (ReplayFast.packedGroup 6 0x379a2cccdd11bcd14b66e88dec854b0a946df41df83be366a294cd831b3514760ef8d948a37360c6ca45158a02174c79345018a02174478a450189fe173c77f44ff89fe173477544ff858e172c76d42c7855614a476342ab84ea1454758427589fe09d415582c71cc913fe27f8e9c84eb13a413a85c91c5513a61d785c71c290ebe1cc85c51bfd0e6615f85c31bd10afe15f85c11ba50d663d787b1075d0afe15285bf1b810a9612482bf1b5509260ef82a51b2d080e0f2801305aa09220efc29b0406361201ac00f001a077c02b835900690e3e1cc895d12ce0e3c27444018f76085c29643c38c62079432983c280c3100403044fb8b32146a104c2090bb508961048d0f044a1404693429b84120a6c27d8d108a07147428141f183e2175a310c51d0bad187e7c28f968c3b3e1c7ca461b9f0a3e5230ccf631ee9185e7b18f728c2b3cc416646139e123c82308cf0b1e3d183e7848f1e8c0f3b8477b45fd9d763b422fccebd1da117de75e8ed28bdb0b0c75342519c3e09422f4ce2104a117966fa8e088bc737cc70445e19bea382a2efcdc71bb9002e0058db68bbb002c6da45db9a1e0a6a104c5db041233922edcce119f50a067f38280858b3f9414042b99fce3faa151cfe51fd502ee05d8d9e84e702ec6ce400b8176002c6d0421584e6361a05dc5db05460b1415c80bb042a353a2edc2731b1517661398d8885033fa414041f99fb607e2281cfcb0a05175e7e485028a873f1c2a145d59f8a150a0f8cfa303e114767d081f08a1b3e7428e44ef9f3613ba166cf3f05990b2e79e82ca87fb3cec1fe850d1e8d0ff61fe8f528ba73c442e8cefb0b9f3b9c2e6ced70b973b0c294cead0a2b13fc74c42c39cd60b0a160ce6905810ab673382ac8a1f398c15544ff858e143c28a8e6109fe39c228ac5151cfd143e2878e8c84a338c4128429f9c5e0a7a13dce2d04f514667148274858f172416385191c4e14a471b45198a3239122e4ce110b8f37ec2e2cde50b87373c2e0cdbd0b7f369c15fcd93054b080c6c0429b9a4a0892101c50104060afc1528d471a460a6a101c2031ae5140668684fb99c233da10dcc7504350b3e639821a85030b3c14085011fe90a061408ffc859f0b3c27d85011fe513ee1408ffa83e307c47db84fb1f5907c60f88fc08a3b14747da84fb1f5514760f88fbe89df13bc7d984fb1f5113be0f88fbc859b0b342868f4a859b0ff47ab42cb859614347a442cb87fa3d52164c2c90a1a3d12164c3fd1ea10b0e16182c909fe39e2164c5151d0d0b0e2878e9485830b0416184ff1ced0b0e28a8e848583143c74942ad855a0b0427f8e748583145474142ad8a1e3a42155c2ab055a13fc73942ad8a2a3a02155c50f1d1d094612882ab0a5238fa155c5191c990a7e166829f0a5238f214fc5191c9509ee165827b0a5238ea13dc5191c9109d616482750a5238e213ac5191c8d09ce13982c30176352c1564273840635da112c22505820aac14f8d48844b080c6ba421b84f613bc10d8275044a09cc28e45bd8e3a2d5a2ddc5f7008e2d42216c42d16c228da170cfaf0a163ec20d8ca3b0e2215ea0bccf371e6a05e479a83ef1e6d05e64fd8b5c811700041aa823701160b820a7c1e7036205e40a745b98002241446d88ae89b72d6c0d3821089b31eb426c441983ce10640aa814e881f2d543d884da810f079405a809b010d10360f3840e80130024206433996322d8458e8b1f06722d621b7c1e506dd0f2611583c88b6f00245a1425d84ba2d52197c32f04c916d657d8a3915c50be60f382f885330a645b145b396a21aec5fb82fe8b63278c60489ea82272d5c3f58bf90fd1043e087811287ab29041ea447588ea2d822d7c80f16b116b64058b588b571f9c5ab45a98fca2d5a2d3c80d16b1001e00388a08b4b1dd45aa43cb87962d722d1c001115d168653f8b608b3f2a1c5b0459d94fa2d822cdca8516c1165e0fd859e81e703cc5a845958d722d422c9c99916b916364ca8b5c8b0f00041704585932e2d722c1c1ef145d16060f3814e882307bc20843d187a22d722bfc1e5010d03b60768b5081ef03dc5a840ef81de2d42078c0f116a103d607a8b508afb077c01a447f88fe2d8223ec47d16c111ee23d8b6083c7078c5aa4075800601d226ac4d516c5133e2678b6289a7134c5b144d189a22d8a2bdc1e70e0908fe11f8b58848309045ac423d847a2d62168c00705a1090e1218b5889af135c5b145798ee22d522bbc77316a915d63b68b548ae71f8c5ab428985122d6a145c28b16b50c8e1918b5a8adb1b645a9456983ca18aa2b2c6dd16a514fe3698b5289371b6c5a944918daa2d4a245c6d716a5112600485a88543122c2488b6c84fb1ca45ac4219956a126c53340bb854202ec6948d2b1a42347c083827d017634a40838d1f1a4234ac3728b531a16343c67c821919ba031c66f427d96a204845a98d091a1e33e410c81fd99ba1a6466f40bb8a7e09f46858d0903fa09f468484490a7e02ec10c8cfb19c209ec277821b04ea089428e827318e62e1463a444984fa342429f8b5119ea33e405d821883fb33cc67c81fd043102ee66e80bb19bd0cce78684491e1d07860f08b5486630cc419981d6863f238418f455f93c230a44f345599b461ed46d2454f943e23f44a4441f883e075a1bcc0090b1e16a2012c02d004a0de2088c11116a5) (q (ReplayFast.packedGroup 6 0xb8410d824885370b8410d829a820f0b8410d8106857f0b8410d82bf1bd9177e00585de8b9f0b84365821b0b9d1886167862083e30b3c0f8450d859e143230cc78d0c31185e3c68616859705e416542cd82f23ccc16648098f1a3d7a401c78d1ec120060be858083671a3c4f041af835e06cc0eb47ff96c205fc12147fd88262d823fbcb5d03b222dc23247f1837606f40eb47ef89a62ecc26b47eb8a4e372c6ea448996a603942ff84888fd320cc41781dc8fcf2d840ee865911aa0f3a3f2c41116d91f865aa8293034e07823efcac508151f762c68c1b0b091f6e5aa85a5181a12723eccebf071e3b023b5c9f90ed51f5e3058ac312811f561c4804106a5024e0498b568f9f193c4d645af96b22c6c39785ae8dcb34843728d1e8f9b04c409784708f9718b42ee81d88f832d6c0da82af05151cce57c8733087a230c0ee47bd96aa17ac43885748f733e243bd8f8a8f6f2d6c15880b905111ea610d82e104921564222479f89d6069c3cec4cf17ba13423cdc62913d11e665ad8293034e0d7a1c3c385070e2db23cbca1513d917ee2fd85e701f51e4e5b184eb033e134a3c8c2af06bd1e2e549849916c1177657c88bb14cd002e17085dd0f2236443c7878b00151e46139800a8f1f082c6be478d96c63d642168f5a85c3350c2de8d44859f0b845b1421b8f1a086c2dd82ce8f1b2d54167804904351e2e10a80ba8f131a3c32885688e132d6c05c82b70e11181634986050cc900e65a880bf052600e407747878ab235fa3c2c50708e91e0614b86dd0ae51df60e281ad13611dee5548aa703b905965ab8b59103208240b285a68eeb1a4c30280fa8ee734840908d1e8ee322e4533476f82be042c0ec476d8d1e1a4c0ec414d839206e44d9414382860534248469783821a5a3b5c63d08c9070e0e481c30b191d963b08bf50cb51d8e5a981dd0c02122232dcb57102e196a3b0cb57102e1c5c26145ab96aa2ad438c8390832715cc0c985aa8ebb0c142c343ef87de282c5ae43ab96a6195c1d5475b8f5a1c943d14759831e1e8a373c6e90dce2dba376c1730dd91d5e5ad8293034e0a1a3aac7ad0e46098a3a9c50b12891b3e2b5854c812f025c367475182e61d3410446c596b60abc362474d82d605ec24846c18f5a07720b7c9a90d8226cc0b781dc8e931ebc3d24747813a08ea3a2cb1d0cae26a20b9c17302ca12423a1c6b30ab60d8a112cb57103218ec104cb570b52302c2d541078412041c1124447888e11f236ec2930dba2d5a3a0ce9f1d651cfe6d187cb1b4909be389887104dd1cf67c48aa91f15082e6d1820b1b491cee32981d88e732d8407e8bc908f91cde4de864d135d1cd67b58f7c8e672d5c5ae81750c7612da398cda30f863692390cdcd1ba9117e786845f1e1d05d60c281750b091c7649e8abd04fe26ca38dc2270452075a385c9451842251a384cb5b0526066c143470797e60d12382cb57102e1b62381cda30f763692380cb190ae22d82359c4830d651bfe6fb882f1bf11bf614a829116d91bee383857a8ddf182c5a946ed89521612371c7ad0f561e8c0d483b88dbb1c645aa44c185262d5414b84c116ad1b6e049863d01dd1b665ab82970526130c3898b548daf348468f81330272076a36ac57b03b106560ca84c28da7077418388d313691b467828f1a8d9f02242bf46cb9cba0bd472f46c796b60adc362c1b505051b0e28384d68283051c0a084908d83234c4d981c912951aee35d8307135d1afe15883a48d7b0c4c0ee88d312951aee5ff864f0d2905262ba81490aed1ae6605849c8d6f07fc0ed46b389022db2356c14502a612421e4c22b16b21a245ff83c88d4f20640ee46a182ca1a5234fc2b116a51a763a5874f03b11a6e6ea8dea8cf32d8c28486788d2f07344d8469196a628943484695860e077446989b28d232d4c32b860b0a7d1a3631885688d172d6c1418bad05111a265ac8723102e16ba201cb5d06120c1c31d84028d0b2d8c0d3868196c6138c22b456d96a61b84326856c879308ac1e48b588cef19dc5b1467b8ca615a233ccb63036a102a33bc1b50a22102a33acb5b05220a9c14443c98e460f22339c1dd0396070c532466196ba18ec33046718ae605d4261466f92ca25845b7465d8cb21972336c4eb16aa1c6455b8a6c8a7b2d74584853c85eb232417a8b5c8cd713ac022834c827b142c2838940827704f409d8b6c8cd322d446785a28ccf2af43d987a4882f105c5b044ad928225140dc84ac83071d843b28a66800f060c0c280068ccb17bc07d466396ba18d4584866196ba2314313465f83ba0c4c46a894a8cbb29bc53688c10e2e07720e3ca6d038e299a32dc7170b5116e651985b8829f089c0a74659951e2a440ee4649885a109c322cafb15c5084e1098b508b7322ec2dc441f883a107a321c2e70b0d10c6218842f03ad190617984f706991096212863f8aae153231cc921124e299a0dbc03b036e15f2316ca3914760762315ca3911b2168a314c9fb07de2d72313cb5d13ea119218ec4e116c6104c13341fb93fa07ec439831c8c4b2d4407b8b8d01e1188e270832709a5176e5a881330baf024407945d39ed23dea164cf5d1e720b222e8cf131e49173e27f8f028b9b3ba478145cb9dd23bf22e4cec51db1171e13a8eae8b8b3a6c75745199d363ad2287c5190a1d170e6fe8e128b8337f470c45bf857e) (ReplayFast.packedGroup 6 0x5fc4294911942a101a04cc0990221216e1fa885a8d3f1a7c34548039c4a0a7471140bb900602ec4868d98817702ec6d8490d9b4636945db8d9092172d5c57d85728dab18b436a490194ca30b453346eb8dd61bc40ee43018602161a47fc4e105d20d32361c4270d8523e65a883ed008a148247bca69183a29b2218c013001e2d84218856b02fa03f246bcb5715fa08223b4cb5715fa21c446b47678ece1da42b948f59afe14a45aa8dad1b5e082c6c8851a91e7087415886ef0f4910265ad8409050d16165ae89fb0b091afe35f8b5a8a7314e40c9c19303b90ece4e183b291e32d543d687150aed0eae5a98a25075523be50c89e08bcb2d6c2108b9b051517862f285e11bee37e46f78de3177a3782476cafb14cd21e65ab8afb0ce121d611587b6866b2b0c19a479196b606d43c8473396a634240fe81068c33054c0a2849a88f31ccc5ae42cd88f22d820bcc1790c310ab6166861884f709ec156427384e636c2401c0bb1b65186640186188a2b200c7b843fd87fa3c4c79542c385921b2c10d82e10a290b0616086cb05863aa2404c2c11d491a661608ea287fb0ff440442cb9e5e0b2a33fc0c70cfe2d4a2b8cb2b0ae22d62339c0c70d322d4a14ec67316ae21e414e8b508ce72d5443a8b5682b32d5c5aa8719156e19c42bb84c302b2065c33948ad81c622b2465c635104d21be21988ca8c47188c5b147498ad61d22409c4eb102520be0a8882e8fff2c745ac8b190e021ffa302c74f0c090a5e14982970dba15da244c0e309111ff65b18ac915861ff426b479f8f3e2d8a3b2c293052e1b742ba466d8eca2d5a217c4e10cd906de19681b6840700341014325885e0c9230ac95d094a259c30a45478bde151a431cf891f1612bc43147ef90de2d6a3eec7dd16b918ce3f78b62863b0c745b145298bb214a21b7c6330caa0dba475c9f90cfa279a2ebc5d716a123a64088b6291cf2c6457448e5885210ac0eb48df95fa2b9246ec4690b0d235e3868572919710b421488ca919b2d5c31e887109e9232e5b088c996322b92463cb6305fa230627084ce917f3cb416547a18c161e8202cc0590af922f62dd85eb01e922ce30484ac91632c744d748af8bea16ec1a648ad8cb21c5c53446fb8f621e9a367c71f0df518fe11586ce884b03d45cb80ec884718fc212842303ad1d7631a875c818b27e44f340c3818603140eb461782f2185a455c46116c122a644a839716d9229e12482a5088a082c6c843e587ca14c45ae485783ae01fc50c811590ae0d32088cb5302222e2c08a48a59e2e228e4048f2907f922865508f8a87f72d4c02d83fa8d831ec4360489f8a122d8244ec98b131a299a44dc19903b90f9678683e51e1d048e010801f1a42347c36b812316a21b945a94899942a157a1cbcebf072e3b0244acec107263afa449cebf17a23b022e8c5d1059122464898e96889f240c227488d943e182c4a2488b96a6287c29f488982421bdc5a845ad8b4e303c2d648878d0618c43ae46b38d6604c409b846e813f027c0ed488596b2378429a88839bd63802406cb5119ea203243fca1f16a521f61328c0506d921ee4f58c0513c11dae57e876a882311441258b6c870f0e1c208408f88ea023c23e433f96b2195419f475d8caa15a2192c3a105ce0c943ae410596a202e4082862490ef06f4006832d00762192150c03b0699036e08e811f05420bc206cc0d901b6025417845279c0e149c6f08dea90df0a2c5cb828290d728642af43cd879a2d4a23bcb1908ed21a6062857c90cf0b9c1ab486583ae11ac2be40fb8c121d3c2f580fa90c712545b645478e9e151a430cdf70fd237e242fcb550526078a42ec35117860d3a013c027005603b205ac0b5016e075a42dc3eb16d9216604a804303b5215e31489e690ab200c7b7441189ba11c440a83eb07ee1042311c5110c45214e5b0850908e921465b0850908f9213e24b8a9316c105360a683b6909b28544d4484b963a2baa0abc15502ae29a2109c1ef16dd043e029810e8127024c109484396aa13ac42148498ef6000c0ed484794d23034537484596362baa421c04503c10b4e020832705a5210657e8572907f063c3d3483d84ca285448384f890772d641218b91047d20e61f6866a906f2d4402083ed01e920961f6882484d72b0c135477183b218b43b8483594622c64575482f82e2068c2c0415b82b6121c22c48299d563b2476585251d2e1712413c68f0cf51d263808ae680bf03bc02f80f0843f22043a442179b46369410b821f03b512163708484904b0bcc270834c9047078403b81e290432d4c2458bfb0935207e17683549037182c2454815823a047c5b6481396aa1c6455b857490231644571480f807a06940f0480d820e0a6c3b98d08843322e410c478d86962f341a9461583da0772281cabd12a61c2a167c2cf0a0505e60bc861485931e340bc82c889df0b3c27743fd82f20ff22ecc2e10bb1143e365850e84eb0b84365821b04ea3ad2156c6cb05590ebe170821b075e3862160c6cb058117b636585ec84e70b84139421585c208520efc21b05c2077a05dc2e1017513fe10d86cb05c213fc77e42ab85c21b2c10d82aa8b8f086c17086cb0b8d16fe170821b0b7d0e66170821b07310b1e10d82e10d960b1c76c451d84360b8428e44e985c2086c274480b84360b841d78e12854b0b8410d82a48493)))) (q (q (ReplayFast.packedGroup 6 0x91e27684e114c9060e3c5884882c7052444d8576822b1a444478b5281930874479827d04c503164838609128103065b0859d185a1682058c9f511fa27aa051c60312ce250a042c5a517da15da041c2f9122a15ea00ac3a1010602140008899002a2d5c5ae8b5115fa18f443880a30d061a1c0ec870d0fc5028e5a88a15018902063d8826280ff2d5c31a8572802b0e845ae80b10102020c03f854b0a8a2be406084cd002a03245ab40158a8a021404180c109ae133c0d48b570162029408a8b5b010a020c44c80c1002a2d5c058883d07aa2d845b18545010a020c06084d70a0a06045ad83a116ba152c33c8a151132142c26781a90172253c57c85410e52028c49d4115836220f2064cb5b0eba18d4465892f16b102064fa8910802b2d8c2a280850106135c2858679099e06a41d08b5d15f202c40408899142a15042a58b530c16087c00a8aad1566032441e84a316b204545598aad0c16087c57c8a15149e279c4f7838d15d5045651d8163081a1ec40c0872b0eee03f40b4877b048e077200ac67916a6182c5b18545010a020c26b850b099e069c0d480b1000201fc1d08899142a005408a87150f5a15e43d380470e3e07642a389070f3623fa08ac60b043e28545ae883d0e1e279c08a89f713de011c2bc87b10f660c1c499838d0d4226ba00acb5316c615140428083099e069c0d483a116ba2be4058807f1132285400a87150f5a15e40238114802b20f451d870f06e6299c33c8b630a8a021404184d70a16182c00b80110742226426781a9043e02c450a8b5d002a215c4f38047131215e43d887b31265058e3058a150f4a1e9c4798897097209fc4d78b110509032630587ad0f4e1c7c41e40c196b602c40008085010602041d0867911322d8c2a0854b0a8a2d7427684e109d6032405c80c10cf22d6c0008085010602041d085450a9615045b18899016213b427084eb019202e45a9860b16ba2be450a8653063e14fc10e889711021fbc258847f02c6060c38c8b56830729944f389890ad1030634e84e109da285441e8b5315f22d6c2a0854b0a8a03440c186570c9a2d6406084b903622d5a0c1cb530c160c7c29f821d0fde12c423a818103622d5a0b1ca1516ba2a8455282848217234c36040c996ba2be45ad816302161fbc14481a916ae0a7436e82970eca052412e80c90c6a1e02064cb5d060e2be406480d1107903260ec862d0192060c4c4847882c728545ac8b1d02c6087419a81810e5e1ca439184750d76142c30187b10f4a2d5c3a7875d03b10cd65ac8b1d067e0cd4304874f0dc60fac3d5433583b218b43a5840c82c72c7457c8b5b0fde0a240d48b57053a1b740a4867104ba1a52085caf9142a08741588b530c1614fc0b486530182034441e40c18d3a0ac45a9860b043a0764316870f066a071c360826311e60604285847481630004042808301020e8433c889916c6152c2a28b5d0ce602c42768af901822be441a40c1818213b433985410a96151404e81631076060423a850b0962114c0ec8b5b08421d3c08540c18182152c27584e115f213b433985410a8a060423a850b09620dc43a58a3b0e1e1ca40e38b59108a1fba1b8c67316b6108414e86dd07221dbc3c040c19076057c3478b5b0f022d4c14487b7043a0ec2058ca1516c615141d0807f0106021400084d70a160dc42728b630a8a021404184d70a0a142c33c84cf035219cc00080810742226450a85410a962d740518289129e08745a9860b0eda19f410f818d0f4a199c19a839d0302062407e87b116a603040588b5d15f224cc0498173045a1b043bd86b3048d0dc65b0831f02c60dc4470850b142a1824483891b06d225021b8c37103b1042e085876488a706042708af909da19cc2a585450e9628ec3878729038e2d64229884596b61084479829d0ce21b0241dc83b0e9606c45ab483b8ce628543b681d916b62d4c304874f02161d9414487b7043a2d643d586e3163a0fae3d886ba86e31cac1b842479186211a051cb630a8a152c26d8b5b07d607bc0428083099e06a403f83a111322d7414e8b5715fa028c3d787ad0f621ecc5ae8307053a285436e887908f21a544fb838c81471b743c088cd0fb6091c0498047014603d2272c545010a020c26b8b6309fa1414361850b0cf2133c0d486730002020403f83a1113228542a0854b16ba2be45ad84db12a22d6c5ae8af90ce6285442280d503021cac38f8b5901fa13945ac8b5b10761edc05386fc89cb2d4c305821f12760a2410e88f30cce1ec4499830702e612b436089dd09c925463b68b53129e0a7436e878110f22d5c31a876f03b216ac2d28609120e1334360895d0e15253e14487b7043a2d6458e87550d76252630187b10f4924ee5ac825b0dfa130412a824291332d8c2a28b5509d6133c0d38b5a822b226408a4935800a0772424c84f109124ce5ae830714322be4184858d13ee27bc461838d0e6e0772497c7810f6e2d4a120cb550f62179c3ed407196b20ac41208071047524ae5b087850a0e01cc23f4923936e160a48dcb5d099a27d448189ea92332d8c27581a708ad1e163c28b60922b2d840c0878490a71eb42bc40d581a203543a5870f0e521b52422ca3b081919e62a283a116ba020c0428679010a2d8c2a083a116ba020457c883510a519e633c8b591462211457c467996c219e45ad485396c2) (q (ReplayFast.packedGroup 6 0xabc4794035816e00d2306c74b0d9d0d9e215882e80bb183402e41618b7a05820d2c1a506cd143e4e9850e840b1824102410f96a6046c087480b9a42347c4e386d68f83202c287404f8476013c12147538f821d4a2b2cef91e010ebe5a980e50ac909ee1d7827a824f049c0ec44a19bee37e4250882a888b111429649d78b3225f4222446793f60fb4233496d81ce25b2348cb090d21274e6e5880a86432d4c50c8321079a26e4242495b8ca60f32291cb59164e195c447872f0a4523d647a895483c33b2c4ad41a196aa0a4c0d081e08f83272c70047338e6607f43848cf2800b111400287c1042d04a669081291a3d264e6908d1f13261b5a4e8c9ef142627aa4e5c5351bc5170e2e1850e938f001437549bf96b61fbc19180bf0419258e6fb8df9049f093c4b147e781fe039407587e692cf378c700827d12ce2182129cdf71bf22184129824f0a5500c601880ee937714547c049619d7e258476045c38a86170a4dbc7030fb1175675f8ec104fe17524dac8db0fad259e3988444922b180441041938d06064c4b3859491272d6c23582109053256c44988288397072c48a4135826a1aca4d5ce1b053d269e7c4842d1f15268e461899c934336b44aa44198342106240fc383103d267e158835e933710046d249998c6a1e224cbcec912b52656022885e932707b4375465984b21962013c02703b5263628d8444931327d42d8436786520d9a42bc4451bad150e222859887c3150c1f045c990ae17224c3c5c50a9617224c1cea11d652606764895b1dd925fe2ff87a292fb368c6d2821703d21eea407c80f16a925de78088a492eb385c13d4973888a375c6f544e989d2143a38acf8912a63e2a0dbc7ad0e2a15e202ac055016e06da01ac03b0069171e2e3838b0b9125c6454896f8b8a17220bacb570c7605d4104496d81c20c1c326832089e32d5c58484f091ff37dc47f8df88cdf3afc3378ec0819f033c1a6482b90562dba3e7c9bd0f9d25ae38c8572893b2d543d885f1093914e633e86bf16a5105e609841680932d5c31e80490b2a051c29c495f9b22257a4b4ca1f13d1259e0a3830e92bf14744af496391fe076a4afc4450f0e0b2220bc0e501d6105a2d1c8bb11b6168a48ac1c110191eee3dd87c303b920fe0cb883e8e4f22ec315459f8e0215ac5744565890a12242ff8bfd0ac9105e5b086590b3e105c46a872703b91d666fb8e008b671c9c20b42c783d207720cec1970eb101262d98049033a0b1c18742e385c605d40ee47f7940e1fda453c5c70b9120364a38bf11295200e3dd81e28d971f0c0f145d592ba07722beca1513d10d9e01e857d06ce0d42280c5d507c10b8650c89e8818f031c40642c99b76031c45342c39daa031c6dd82c284373b540638dbb10060b24365821b05c2140479247a99b76031c3d445c99daa172213acdbb018e200c13a43af818e36ec1d746079daa181a1ffced507fd077e06381de89ff3b540638dbb100613fa2e3c0c71b76171a2dfc0c71b7616fa1ccc0c71b760e6228ec0c70a3913a60638dbb09d1202e0638dbb10150a960638dbb054909260638248820f031c08344459b76111215fcdbb018e0afa2efcdbb0bbd002e6dd800b1b8e377a2e7ced51b76031c40185ce83f324540fc43e1922a0f824adced51db925666dd8dc492ab36ec6e146a79daa3b7a1e7cb610e4a2a441e743ef902e1a9a163c3ef06990aae6dd8ed5018e0aac2e4891b058d254e21681e90ef5254602280ec929f0bd4266493b8e2223b2499c60b02d212b22e0c5c104f507865aa804516aa055427b81e0813f2d4c50f881a80cf01ec0ed402b80ce00ac04f41718ca222620a8c17102a21602497c4f70695246e4498eaa922b24545b08fd516523f5a48acfd50ae23f5a293cdf10a4d0bfe0c0857114f21ce20cec30f17d60bfa0cac19d032923fe40e825316b11fae5ac8de31bde1faa459c02903b51aee7be8f170d75226e42a8f809133241448381d885430fb415048578b8a16ee2e1850e809316ec0248b54909f2d6c15880c30d152126179835481f71a1c48380fa908b107c3f884ce9077172c2e847d19bee093c6fc47c184a6372c6fc8dd511050a3e15881a7052602e42c8828e8ed70ac405c87988ed3348468f86f50de62dba3aec0c716a6342c3b9824889a313b4268429b8b4607620fec0c705362032063ccdd19be07f40638b528ea7375c6f5827c8e431a6475b429b8536041c3728d0a8dff2d8c20d85910d09181648186048df7069c2cdc4eb09a10f3e1e78c250b3512ae5a8811b09551b8e75f84a51d811b1613d8e011c2d152e75f86151d8115162a5854508411aee4518f6a8d2327e434845378ed62d720c9c53703251a863068057128d1a4631e899c8cf31eec3d1441982fa106213dc80304f50b0e40182c28a1f200c287429f90060a7a2f4c8030bd1094640182508557200c15545c79006171a163c803058d168604985688b3b141c3a9457b96ae18f43b44547943e12b22a0c5550b2d13965ad8591066912ae5a8803f0c490f9e50f83e689472bf4572447996aa01143f044539c0a149c29a8720885b213c3c581da87d710b45b143b18c061bea1d0c7e916ad0dc627684e109550cfe5b184eb034e133a19acb5b0f822e5c362431f920e22ca17ccda30fa23692142c6ff16ad09fe75f89671d8109f67018dcb0b31) (ReplayFast.packedGroup 6 0x2172126c2f1049a205229fca1f13c1048629f81210dbd0fce5aa84eb07e526b638c8afb038d0aee5b182bb0852075a46ec8dd03ad021e046808693471c6457d8a6c9093138442441bf837e07244a146bd8d7a2d5a4cecb6309da133a4cac9a10ab223d221ac1a9099d10ce21984350a92224a4c6cd9116aa35f42ac898c92d713f4282881492d33c3c786886d10e625564e289cd16dd13fe58d8ae4843713fc2e8821b12a314c4772492d96c22b0c060491596a2010408d80f091db0afc4ba48b7942a10ea1daca1507690dfe50a837e91433c64451488596b20af43ff40b596a20b9c17680b503b60bc441b447187c611c2420c84116ad21fe5a8882310fd220e38c88ec90ff0bc431248698b222d6a3c9c511064e1e4a2bfcafb0c5a2baa177c2ef0afd214657d8834909f14243c941958ce206540ee480f96ae2c2403f862c8fcf2d8c2c8833e835f2d441f6805e80b306bc02c44539baa1fac6f884528f9b2d44149895083eb2d8456181f48f7b2d5c438896a8ccb07643b686648dfb2d4437e86248ea7164457342bf83fa17646cc89a11bae0afc3a98b568f7733d428741f3873207ca3aecde30f811d665a98d0b0ee6147210bc2170ab22d52039c07b00e608f2388cb5715f616a21d7c3af16c51c2e2f987da8de72be43168ae28ddf01e403982008d970d041f746c987fe183a35ec63509e11aae69086f31a3d0c0e3d88578832f0c0c0ed411396ae1c4c2bb819702251a8631e84f08d171ef40ec4373956a1c641b9465f95fa14e232ccab50e1e28ec1b9464b96c205fc42842fb857a0bea09bc7cd026e10b2313c8e30e890e161c2834e8c03287c44c89e08b27100c18385928bf73e64286414391423e220a0c141028615e22f2c5fb03b1170632989a88b372a2c5468658833f067c2cd45a782fe08ea2d1c88312e916562948559134102665a98119013115b655b84d68a7b106c26b453995ce30c457145259c020a7a20bc1fd082d148632b85a68a17142c5b1451796a233d43ae44fb8b7a1f8225fcecd0c0d12f62dd853516ad11565ab85bf08a911e62928e9688ab14d42dd44178a5226821f9c99516a90f3e462892c875f106c463435189b608c41198350871f038422f435196c60bf419f43219baa2212187c9090f3d0b16377888a815302e405442818c960fca0fcc1f9050109ee45b8626845f26bc61089ac841f27e408641158ce602e408a420591c228943eb41f38b82272c13d41a58c1605a20c9c3130cbe180418b416d90123ada043c22f010d059e5ac8723102e2762058c3130d7a180c385403d816200f2054c6730151043633e8968815321fc4f440638ec2196c14e80930a410186030816c8093208c0ed403d82ce2d8c5aa84eb0a7a2d6c0d3803d008a11e442f80a900c500f65ab8b510c7a2c245aa8b6316b6069c0b384eb0a1614f44fc819307d610cc5ee8435097a2d842d1830f021a08ac1068b59007a0694336835100920a7440788230b7a0e3c2d483ef03e621a447086a083e72d4c50f8485122904365b085a316a227e431e8b090a1604345a98a1f13d1064e5aa8b5b067e2d444fc8b5516b60cac196820d058a15f2054cb5516b6069c2198bdd086a12f420d80a880c72d6c1498045034e13ac285833f12320cb4195820f041a224c4df8673017201a410e81f316a6287c305809f111a27a43cd888b02d225040a986ab069602740dc81dd0c2a1eec09987a301da1c94391806316c22d642b5823e821b2d845ad81a70186213c2f286c70d162d6414e821d034a16542b981930e2207640868204861f2d845aa8b5b034e13ac339867d0d0e14e43418b5316b207640d287110e5a15cc2d4829d07de108414384550c06083410e87a3007a1b2a162c9f90c7a2c245ad81a70ce61a1c3418421053a15cc38b871103b222ec2dc899d16c2285418388d90c0604f2151c2a3058907d65b0872f12a906965b084170fcd059e5ad8b630eb22f7425f841b086a10cc1f58b57161224245aa850b0a7a02a45a8863d02ce08ac427853916a62d444fc8b61079e28640d2821d05160a7418786c9064106962b683af060e268c0ee40a996b62d54275850b008a1334149846b08f2083c42f80a5137e208c0b081a503ea02a20b3cb630a161d645ee89da815302a40b384fb0a2d276e5b08b590e5e25523acc53d16aa242419f8b5a82e32d4c0b8888a800b00143ac49d987e62ffc34449d39a421bac68f47cf98421f3a4e3c1070a35266e766887492cf3be42e549598eda045209dcd210276347a13fc99703c209fc2e288610b750eae5a9860b111e0eaa29ecb630b222d6a07bc0f701e21894049853c81632854058495596c22c9c47080c080a7014c03a493f9e0e3c6a2c9cbf90b2509f64de89b0800b378c5ac8967000a09f2479c99b1b451aee35d8f8c90ef3e240c18f8a8d4f368c3dd8da48bff17fc3d240d581be03522f4c011001e21da160c5e90581094612882c08bdb17a42f642b984a217b20fcc1f905710a8e0fc82a28c0f1a9c30348ad8d4e3bca43ac6a71de109ce1398958817702ec4ac429f9c3a0a7a422cdaf12a9064e0c98b50870f139c1c3471d958e24fc38e42f789da0bda417c84516c505d60ba8b5c8b4728cc2d141b7836e2d5229cc6730a710a3e115828e8df71bec5b146c38d862d8a415c87516b51b3e07388ac816f))) (q (ReplayFast.packedGroup 6 0x383c6bf8215017627f46ed82511356372c2294025804a35fc10a80bb141a0ae4707402596b628d405d85d9020e342405c82151afa0a4c0fe8cf504e636445ab88711c1e289c15c8025020e342c50f81fd19ea03ec33e8b571b9614d42ef85e31bc2089c11486fb09f21d2c2b783d507d62d8451b8b62804b02ec2ec81fd19ea2d646f1822704522d5c6e585df0bc6009431884f4804b02ec2ec81071a1607f467a867d143e0e0c1f380fb09f20f545b08b63017617640838d0904e6364415b82151afa066c02284eb05fa009404a8962946f0bf42d646fb83fa33d408386fb1a1528d60058dcb1bb2178415c8e0e9467041c2ec47c596b2378429a87c48a57046404880f8803b23fc00e82f90a55283600585e11b9637624fec00b1bb617824f2cb531a161dcc0ef48298016178437acdcb1bb112f66f08b590016178c2f085351b9a37621ccc399097909ae69086f51a3d02160428b5482df1cac1354145828a05ba3aec85116ad12f625e875c8f8304cc08c895a81332d4c05c82b101310bb64fe89e480932d5417684eb009115d602380450ae91b3e32b8a1913510a162dd87c1050a283232ecafb146219740ee8c1d0d9d05160a28940816323f405845c59b46369400e87c30e29144e4148996889321a4213854c83c3265c0f0891b0b890fe61fc8513089128be5b181bd087d28b61158b5a84432d644478729044119465a9868f0ca20b12387c70f108e22e40ec4407943e101a399c0bb04e608542ec8d910e6635f2487c90f123a2512340c41f0d01256e4ad8b5294572c7457049499292303c1d84a29853a0a22444cd211a3e048c444854a8adf1ca419e43a181fe0e82232c3eb082629a21bcc2b10a0e0fe42b78378807b2d74232803c8a432c74290446585ea1192513c19b051925560d384088f4f36442ac8a1c8333114c4d54191833206443d3413f956e099a092c125027e15e21d3c09d074d1c0627e850516d906ce50f81b28d6f1adc2cc44d189a22d8a1bac70106e921364708ac30189040e4aa8f0c819b040c06645f991c221322fbc5f70bf2246c75b481b90362d4a46dca1f11b622644a0451b83fa146a511c2e7107128865b184eb09a50016002897486432d6c707832112e928766cc89a0943726ac14f83211c19285e08381fd1a1619f467a4a1396a201141f681af10b1161e195858685430cb4150417b95f61d244288b6082d705ac0bd83cc9423209c44c4485882a18fa1eccb51090a0f624fdc2a705662db2468c10703fa342c1f38cf4916b192c0c380fd0302142c3d0429b91a222d414d47c59bde38123dfcda31b4a1efc3e28b6e8cef11a433b42c785f20b1a4a5c54b132d19ae05e846b05fa0b9c33546fb8c621e22314c909064e1f5a1c1c62913cd0d4e19386fa848b0bd41a94145828a252a032c38313f5013602680650489283e6e581f292ab25547874a0d8fa2202a295c7d10a562182076c133012203b2067c3ed019d0e7e47e839e918323045b14a0b91c6061a06dc0db091a124c40a40cd819a0344245c899142a25020c5c18b091510066d28da31bee37e447f8833080128260d4840a8917063c261415382d2122c0a981dc940f05dc23e4a0593a616ea501c5ad16c109fe759899704fe3b024e9c8ff13a527ee176835286b713841ad444b87d628c422549ed96c213f4240818693bf24141bf453396c6069c29944739eee11cc7bc49db96a6182c25449d983ba1b040a287a68a7b2d8c270853c8beb2d542fa85aa93a714d44308b5900061f440ed48b380f222ca008c0bf0076004211ec04d00ca08f2163c73f058e085a4e6c20d0a990c861158b571b960c822cbc2950b2d272e0ec88d9053522de199800306e90fbe18388d3116d081e1f78b5680eb03540ec40518c5a2bec571403f956a220a012c20700a2046c01f802500e90d8e12a8362938b13ac022809493872d4407980f5008e1d924dfc21d111e090a4aec01f0fb123b65ab885091632c64570427f932e09fc4ae8ebe8f9f228c4b38f18866b2d6c38d83348f53193c4de8b1d0f9e22c2359cb630856102a02dc2bd00b60802323c56b0d6518be31786470ad11ade0fe86b685931ea41648b548ae315c45948b608cdb161417a834c8ccb2d7407080e7060e16322c9c0eb01ce1dcc4e98b52889f2d4c33e8a1907990ed604e83b484e709cc6d180bb042a35fc6be8bb51b490afe227866483e707cc5ab42a58b262d72031c66d00c50a0e1418b5a80b30a9415f401180220162427c2a511d9044e0898b54833f067c47a45ad909e2d8a1d1c5ad16b1021e1d180868f271e4c5b1437586ea3c322cac59511e9007600e8019042d007e011801f042d07de0c081f70f4d265602380ee87370e6c18b4533958614cc5b0465d94622bec32e498d89c208da4afc4e10c650b2e1658f171e3214c477285ca905f2d8c270882e90ff28c4473419f8bb22d8c2ca89951afa36646c88511033d11c61ed847090bb2d5c38c887112151c060f683328d6f257c4c646b38e021d2423fcc2f15c111ee484899c86ab0d54360418796c211fc5d5847a824f061c09343759e1e0f9435b4163935a058a1aac8d306ea250c4ae8354826b2d445aa804510fd04be3598135025e11ba2ebcb5516ae1c6414e84c702920fba180c1190bad0b9617283008b07270c2c1428385621c6c14146df89d6) (q (ReplayFast.packedGroup 6 0x93a486c90d0b7524d67c48f8b0e7a126440548899112143a17cc73f05f224d237ccd210df2347a51ac14312aa2dba223ceab02da285a21cc439088d229e7508eb30a251b8e23c88a684f73a5c4b740239bf209ec6fb40218046008437140e381c2038c2ea401b81d603fc2ea40198032006c3714a2796c22b9c3248571011d285e4cd84790e1d24d649a82168cef2d8c11986768dcf3e247c581430f722a94373428190320a02076c0ed16a1158e33481dc803f007c405428599ea146c5a88543050915362b1854c8bf32c9c32a85f8832b23dc0e3819492372d546be873f12351116222868091eb078477645959b3223d2292cde30b29082e5198875053e082c5aa8d7d0a521492507c24f048528360c5867103b90a7e42b829e940f265c37d45c98fb21722501c7870a5237aa14fcde31bd618ac14f410382060cca385c16d0e15257678683e31e1d1e1e362801d0d011c3e74f87868b47378c5ac8e970e42168c387873f0d023a7a2cac8570b291f2642b844489df0f7c10b41038f92040a02cc4ef00b123ee409834c8f0f1bd4387465d96c623942d645259bc637ac5ac8525053e0074315cdcb0a8513be00e86c4856b2d8c21382b487c30f847cc84ee890f038c07380ff0cb910565b08487082a05dc2b580fc8b4f23ec31545998b3216ec74b896f12ba0aaa15ecb59057a169a013cb51008a13ac4e28027069d14766c887330a3a1e1a4fec96f0fa223fc37145c993a61722478c8a31ed51c2e1c5899a8b2b37ac34045678ace15845b642fb85e60d5a0d1cb55156a23c4360870b03b9004e17d8b58801f2d8c009800f034616524f2c7c51b9a114a350ce9f0d41278e04986b10459272e11987f0833f27fc0cf49b78b7600742874975956a1dc228ccea10a31257e10e82889173021c3f8489f87d628c414c889f16c50d7e2cc8543024623ca144cb5b06be2ecc144462b917218aa4aacf89154a3e2a48ec1fd0f4e35fa48dc9c70a851cce6c88732921b0b1c2a1470f93361c3c48d8eb292070a7421049018826141c193895e8f0f215c3c38528908b1c645828ab3120107f60fe89a1108a243428d46819b962d5c36286810a6a378c2a14145942a0512451c8a3116e3c5a47ac9a10f1e041a46dc5430f1e16621f9c429060a1e120c3cb610a0e061a03bc3f300ee210a13ec64d04f923464db896e915b2d74584858c90eb17643f545f590e217d2414c51b0a85202650a89e08163285405847f7813a194c32a8b5316b20ac4115823a8f2f2d5c31e8b090f79168e74b899b0e1e1f64759801f0fa23a7c42b85a2806f1fdc5ae4031806e00c2083c1071342211448689c68e6728cc6cc88450f4e35fc4e3441796aa35f42ac84168bbf14a442b85591afd031e2ef80c6833714b42ec85e10fd6066a0efca3303bd1c3e76788748df73b3c45646079d9e181a2fbc8090bed1bd64048eb88d331a642fb46a18d323ae214fce03053d1a06701897484e709cc6ec462f84e6376a005c273001502ee05d8dd88bb302ec6ed452d8176002a164c2c90a59166616485988a530b246eb41fd83fa14a22e0c1fd0bb1041e0838528853713b428584d6826f0a6c0ec405980b2283a056c0b3015a04da2cac68116c513fe38788f681bf037c46d407396b22d840398a06897b22644e541f380b207ca212c6a116ad05be520816e86a70d4c5b143ef8d1e18ba180c30116a10ca607f83ee80230ca400843a1884a2d421c1ca190b8109ee07183a084a32d74302827b03b1067e47e8796833313fc5b04095946213fa012cb5b012a342408380250bb202ec25e8dcb1bb21f1416089ab1c1d031e2f08198804b2d8c06380250b222bec571402596c6025468481070b2a02545a9819f143e009474b88fd0c162d8c0638d09020e02fc05e8251123a2484493890f062e142c5b088e505320e0c0d3888316a9094647e80a8833f2d8c04a8d09020e176405d8327033e27f46ed8e0f04a226ac6e58452818f0254684810716a61ccc70786f50bb21bec0634733812a342408385d90176383c399809516a6009474b8829143e182c1ea8a3f15861db4203482996c202541f58d09004a3a5c47e88290ce60992414ce0f020e176405d80c7052620a45b185ad062a1e42414c7a713fa376c12889ab1b96114a399c8f513fa376c12889ab1b96114a37dc3eb01761e4c3d389fd1bb609444d58dcb08a51bd65b1832707d6009474b8b55034e13ac269850716c228fc520876d10d5101e48784068b2b031c299c29312a90e0e0128e97121e14cc0634315865a0cac38d40c79c1e176405d8d7d0b2a27f46ed82511356372c229409596c60e0c0128e97012a031c46885d90176383c414825113561bec2ec80bb0ab202e46e58dd908a626842ca8d7d0526289c113822905fa1bd41f58605062a1a3c43546f593ca33d44ff86f50ade1a0c13846fb8f8a372c6ec46f593fe240c34389e28adf0fac18ac31514050e0e0128e97012a23442ec8d9104e6383c414825113561e9c6ed8dcb08a5031e04a80251d2e2d8c1c1856f0dea02e40da82b70e120a1c6be829d0b2a17d406346f58f4e0e0c3998e0f16c602e410a8d7d0526069c414840904a226ac37a87c48adf1ccc70789fd1bb609444d58dcb08a50e0e5b18afb1021066e4d58250833306641284095812a009474b88f5142e041c4358d0a812b) (ReplayFast.packedGroup 6 0x1b8a13fcb5d0c7a097424e830881bf2d4406f89f910fa09c448386830de504a657e878e824719b42c640df96b609fc7078b5102522d8419489d71d2e33cc2e08b630826138443e89090c66142448685d90bc20ae44838b571b223aac7cc8f231dca3de45138a170e4a1c5c0288d0b16aa35fc6f18875162e2c4434180df0a3626ac13889a502461a6439089f314023c3c77c8deb07fe1bdc3df860f0da200141dd8e9f1e023acc77689971112144a13fcb5110fa2d5c4838b53144d04a67b28ee51c1e2d6c5b08b5110fa2d8c4848a2b02522d4443e8907142e2d5a094cb551afe1e7c2c5858f147e3aac5ab8b5113ae3a5c43e89070e4a33cc2e081fd10ea26ac390819b0d320ffc6f189091f322d8c7918f7916c2289c3248d0b0e2e01442d68b1716221a0c06f8d9104e2269428d89f314023be478786f70f7e183c23085250c2e3bb474f812904fd28fe5ad8b63034e141c510864916ad28ae5a8887d120e2d4c5ab8a2787860142512c89910f9285e43880510c6213d23e1cb1d0e2d17267c48f8b0e7a17220efc1df12190a0614087c303b927fe19384eb034e1e7c225881087b32d447c48f8b0e7a1ee455383d88a1b1434387427b8baa09ea271cb630a1206d4209829887b317c41ec44d596c6138c0d384d50a1602c24ebc9ff075125fe3e886c492fb06b426f495195f618b457248f38ac21752464ca311191122624487b88e2f1c5c570447f963a11fc3ef46ad8d5a077240cc3750da104a677c81288e4b2c745158717985e2b9a230cf0108c11796010801b058d11864bf85650c2e22fc44d861f08c21792272c01909c91bde4cd870f0042006c4be85248d3f14a46f5467f90e21c643f144c38e2e0674261464f96b619fc33e869e833f067c343868300a1025657d809488b73e244d3845b009d148e45289510f9d07160e281ad088510062dd84010a1d11162228559080235fc291456196b2193c40c83a2889315442b084488a3b23843928b191259048e679890d16a2147442b8d211a3e048c37b88f29373159445f454d8aa215322fac5f516a922ae4558f648f9f17343e745658aca213a4bfcef90c2516ce5b08a910b65030e5ad80c30d7d170e4d885c308851d1651287448a4314845ac490181761782478c64d0799229e0b784048f871f0c4bf475b9b221d6a414c02113ad202675589ab0e42285c4cd86c500461f623adcb551afa1564414472f914e3bb2359cac30e5e0e7233ccac30eb518760dd86b2825b1c9433c412b9d2e173a094cd211a3e04a4095812d0da222fc30e46f99eda2402286c3e71d2d04a609486f906e90eee45f82ad114a26ec404861f077618847b281f90a1a11867c8846111e10f8e7868f0f07b60f8c38046e39d561b8c155493392662d4a4c3c8550c3e11847bc407581f601d24aac75f0a8d22ae1dd88aa9143229445083e5130e172a48ec72f1586182c447839c921b170448e4809917e0ab428a89bb0c423e4428681f88fbf2c74573478f963a2b9a3a3ca310d9d1cb658e84a28c3b2d847bc88630c391b9e31787ea8d9f2bf458d8aea8d8f14040fc459793a6243210bcf0d1e1e0f941ef89c9042e165a164cb531a161dcc16446bb963a1b9a33bc12f106d17e63b688ee8bcb18844aa45c38ae21d1a2cbc9d30b85154e2a9859684af1a3c12b452385921b12272c96f0b990e4e51d8a390eda278215ac78f03f9030606082b516c60e4c29142b596b60ad42c88b62856b2d6c15a8b6088e31c541ba86ba87272d6c11584e486970e4c1a543c19e1a11c478743a591b21db2198c68f10110c8e3b685e48577238c36742b596c609e60da82b4824f09e410440cd93720f02060cb6316b616440608b5301721b1c11982b706220cc402a86768183289c5b18b5b16a602e415b83110b221b1c11981b5074a2d6419185f9164e2854470805505fa0aec1068469133a00043ef80c10e5a22640ec80cd1282049c06040cd819a1d92513cb5b16c606d42c882b516c1280e3da82968d17221c34549a181261ef2478cf7916c23e447c98f891f161cf47be849911e1187630d861c92ab14340fc478f8f1e287239dcf0101c626020efc1070f1e077a202ca250e7610124a5ceab0bfa11e434c474591b21d1230ec621113607e47c8850d8a1a14021fecf1707f9174e2e98f8e8a2b145430e49018a2a3e0a42ac8550c39213e7838f1c8c273c1430945e39e0a3c72296c52d0bc5002e00585e28bc314b42f0474380161782310cfc30c4107c67e181f08a033f0c2804569812615a2055c0ab0e851a3629c8a268cef2eec33b428185022d6206fc6830d19035e06b80de87e3162c1f843f387e62d823cec79d16c50ca64808b62859314a4164416f82de2d82008c0e50651003600680108e171c2c223452983fa14a23e3cd0b1afa041c5aa8cf50a2e280a17cc2f9109d077e0ef89a08f170ffc30844f792963bb217dc4f705f5172624b8aa70f161722081c3330f8e040a089c1490ce2044c0ee42bb8a12015415d82988daf15c43c2413b8276123436b4213828625541098862947b2adc269434d808e0d324a3c3db070d1b9e32a89a884ff16fc13f45998e7e16620b1c163085d15760e083b685430bcc15044df928630ac4a343f189be15741f8859682771b5c249813a84b3050c4aa82590dcd064e47e8192946f3a5c3a04237846e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d657d807485a316ec2f040758f7a18c403a42bd91fa06cc30281d882131c642d58ab50be60652039c0c100e62bf429c407b8eda1802039c56f16aa01cc2bd807880e715bc5aa80c115fa01ec0398ae680f72d8c0da80c116c2142403d8b63036a0adc3f78509163a2d64114810900aa2392084cb63036a0a6203dc4a307d60a6203cc72f0d062892039cb63018204a41f68a150ae22d845ac817f0b16163c2848afd01720adc0da86490d1a0ce432588e301b60af413082270452245418080f30c4a0bf40ed83bd09a601cc249807b0dde01e4246834305a204243f242bd8ae22d640bf8afd110a0af4027807b013a0e9c0ed80cd130a000c3f482088adf030457e8b630e1214e45b087530ae220441f5858b0b1e0a4c05c87df16b2192c06d878f13f209c41b686830d0e24242b7478f808a18923bec9f5075100f601e88ec8dcb22fc3e786e48bfb09d430b8981137207c22f0ceab01be260c2b282750ef90ed65ac82b1076a08ea163c64f0bc10a7e75587870e82165a010c5fd0d32008400d82c7053d1df630b860e8ec72bf446444898b76122234bc8bf0d2d1d0e5ae863d10b907c644d885503e10e3e755816d071d1cbe4fc82708e4b2294280460f8c36183a31bc9770a01183e30788bf0c6e07e2363c6fb1e01165e06f89810042006c2cb41f18c9e07c436342799d2e09e20a7c14f05f91bee6f18b59136e0eec17c4697914a0ab428043979b96378c34d8eab16b22d5c0028741072d14064dd861f0c1e14040fc45c1935617021cbc981112a0e5c00d84110d2d1bd645f8f010de91bde45282a28deb2294372c2ad05451b8658a80088d2f037c4c088290b751a0677180df1e02213c45f817901660a8e4dd861f0c1e0a8c280c5010c9e17ec455873487cb3aac3908741088e181c30b861b0c1e0a8c280864f11360f9445f46378c6e1402059cee301be3c0405945d39f1a22ac2e946379136193a2e0c44712fe20222ccc743056b0ad431744f78b2a18ba1f2c6d10bc63c3478783e51e02275427b447992de11e445245298e8213be3e48680893b2294371847985f23c020e5c6d10aca14c40e542cb8b8e159478082ca81673b8c05943fd8b322d721eccdcb12010eae50a884c871f3aac30884bf08f21d0219fceab13060eaa18ec4b913610c266f18a07093a0eaa13cc3bb003a0c2212cc3ff0d921c3c7868f0f07ca13bc29241ff96a61b8447841df8a3223d20b5c5310a5102ce05980e700b1037e755872e81673b8c5ae88a5071e016675588a0807b037c5b1803d0b222d6a01ecb5716a20cfc5aa887101be2d8c38c8b61084e2bec01e8b530786286433e80fb0c5a01642838327063a05ac0b140599d562d8c5b080df01662d645ad803d16a62d4419f8b551bc6383c6798d0904f236443728d7d00b217d474b85590a1e14642e081df0bb21fac4d586a103c2066c2fb88710e322bec50c867d1e463de46e583fd02d60eec77281ff16a628645a8867d1f123e2c39e83d9154e1d8c4f98a01112e09620ffc5df0f9e09d42b28ef9117e0ab44dd85150c9e18dc1678f0d1e1e0f940fc81ff1392152c1f089d3043618847c6433f96a200f45a98b6316c2037c2138b5b0cfa0cbc19f46378f9e26ec32782cf03f20f847c6862112ce17422f0c2cf094f1cd40fc8f8d07c1058e5aa84d7141215b40b142c39c1e143c75583bb0bbe159445f889b1e02187c16187cf07ca1cd443b85fb1f1a1782212c021003628121fecb5710e21092161ce0f0b960ff439a85fb059e07e41f08f8d0ba61cf443b85d511fe0b0a0b5cb570c6e05ac25345e1859e0f840fc45c98e6a17ec16781f907c23e342e985c91075122628c88f51e0109665a98a190cfa096451a844f1102193424443ab940e11e40f042f98b8e11e42ef41cb9dca26020d6c1cb097629a40d6880c84eb3be430341f38b82077c2ec85e10a4e17b44d586990d920ffc7868f0f07ca1c3c4e782f8816700f41d58b50815f07cc1cc8ea104e9016634f8058815702cc05780aa856b170415a890c8b2b1ccc51985948bf73e4c2fd41f19f2207c2327cf910bf518867b68f7c8c273a8437a460f9f321882167cf99059d181e303861287ff0ffc30944bf897e183a308c6070c1d14a630386108a4f14a4293461d90ae149a0f0c1e10df5177e0f08eee8b8f265c77745c3932a2d4226ac5c70dc5111634284d485d70bac22244c389862d5a21dc43b0b85147628e8b6082471f74091420b83be082a231c61d16c5118646d86b68833089c20c42eb83be177a160c2c11295031e4d580c7129500f606f803d16c61c945ac8b51145a2d5c5ad864f16aa03ec50a88710e320ac457d8b610ad61bdc3cb8909120a1184316857f11321a7430681b1081e12e417587e30c6e07743be8697048e211c3ce878f08c51e5e43e8b508f1f00543f8464f8e4a2d645a880df16c62d6c5168b61084e1bdc19f864f065d1c965a88b57110e2c7439280fb0afd1c965b08b5116b62d5437b830f10f91bde06f886916c519b65768b1115d5179640c88be807b17945ad8b5116ba2d5c31e8b6101be2d8c213879716122d540d3829913f200f22f2cb6301be16445ad427f90e227e413f44f190e22d7431e84f08b3322ec45645139dca1f3a184ceab061112762f2850e88c318c43f1426f902e09ba1ddceab0a1e27f437143098b32) (q (ReplayFast.packedGroup 6 0x271c2a185bb03c21b4445f889b0c9e0b3c0fc83e11f1a1cd44528f010bbe25bc15585d504de33d2060c2b1047208d45a982bb0f09003e14981a70d0a003c204841d08d502ee2ab82d5090900863998d9116aa35f42ac89c712e5004e14f8f00801b08045ac82af16c606d41268b610a12003427582b70c92134a006c02116ba2d542988ef9040235f410a83d916c606d45ac80c10176004c2c5858f049a2d840bf85091ef2003475582e11d2e3d947918de315fa3b8c70788e90e921a343248a3b08fa01e409d8cf503fa17643f589ab05821b2430b805b1a16145c3e3869f0b461d046e586d10b2e095a15bc909065a0cac0cd871b0f31095e45f863680b7232c15b40138182227c322400d801a09345b0400d802600845ae80c116c608045ac82af001a0cd4126817f16b2191c1f9871b0476027412b82b6802703045b1800d00422d741008b5915fa2d4c05c801301320cd4126817f036a14445a9805b0ea61d24346833908fa22cc1bb83fa866b2d8c006851100422d741008b5915fa06d414c886f06690b86010877d16b902ee060802116ba02ec32f8b6081770d6c1708e97018200845ae8f2304022d641578de315fa3b8c5b181b51c1e1424271828d12120cb4195819b0e361e643c88dcb16aa35f414e821507b202ec77c853110fa33d40fe87eb0d3626ac16085c10d921b4445f865f055a3de428088a50dba3c0403f829f056e145a1adcb63018200845ae8afd036a0ca43118b6107d6239a1a1c8bf05410b86010877d16b90a8630b81f08493053c4354201818200845ae8afd0fbd066e05c86730a7e2d4a0ccc3eb08260662083c0b90ce60b845a9402191da2d840108b5316c60304083814f11de242432485ac829f1a4c3478050820f23b45b08b630c92030401088ed16c20d0c100864716c606d4707835b1afa0a8474b814f1eca0fb45aa817f0a120a642c7858b0c96023c09d8b63036a2d84284829916a6191c6848a33020e17643f589ab1d561c84305819b0d32286457d8de31e463de432287530b6a28ec58b8b110bf21db44838899142e232c1f7865319ea3b9424d82490d3e17043c3874106fa09dc13085db006a21dc2fe437d96c205fc1578f79009e3be443b8018866322642fc420181822bec10083eb15c508065b181b511da2d841a1800d06620fb45aa80c115f60d6c0bf82af0a1200845a986450ea61d2434685b514760ce41f9864b0bf21db41be871b120e226410086ef009e285c329856903b622cc02083a086632d8c284829908520cd2150c02116a6030421c414f95f60d6c4768b61068605fc1578b630a1200845a981b507e2104c20b84e109c60a34150858f12120cac197833110fa1c6c33986930c5a167c0a7864b059a023433b446185463c0424c88a2887321ac349868f00a1105e0108b53018223f443583310d2601421adc0c108fd053e5b0817f16c614240da84130872053c146434381822d6423f42c993320ade57d88e90b6a28ec03d428d86b62d8a00fcd09146614b415c86991afa041c7b2869b0d8a1c3c3c586171a12165434d86c51eca2d4c6be801f0b76077c2b288bf054607c43e7873d0b8a202c155401f9a1235f44e3891b003d093e113871b05fa288a00ecd09138e33d45a982850e7e00742dd801f9a122d4c2a1801f08c1093606080e284173aac0b680f71dca14c44fa84bf1d2e185c3a081f1140e072c45f40f79d5605b422385e107fe085c25140358e323afc76089610a96259401a402180422142071cafb119100d618c887880432d8c5b08021006a2d543248792806b00845b18b6101720adc0da80c1006a11fc5ac817f01c62d8c0da8b610a12030405c8021006a2bec23f8b5900260c9c3198a2102fe016c1f685f50692285403985ab053a14ac312817b0d1a22cc32540e381c62d8c1938509036a00d457d8b59002618cc26e829902fe016c3da8a3d14420de438c83ed053a0a5c1c8874f008e01941308b630b16030457d80b9056e2b9c50b87810ffe024c12680f481c70a240bd83f30e3501ce494891313d501560ef85651e0222fc1568501114a148c4ae897080331c84385874107fe17f430b801901c617940f8402196c62d8428480b9056e06d450a8683142a03047558b6316c214247bc80731dca02e415b81b51c1e0fb402a849302fe372c1468f6515f611fc6f18013053200845b181b516c2142414c82610b1e0a540608afb092605fc05c82b70f02130438b817b0d1a024c3ff864b049e036c29c88368043163c2c582891e4605ec2da868d044e08a432582fd01b618cc32e8d7d042a02ec07b8e970042241c50b8cf506022454312841712c6269c1a18453018e1a6c3628ebf1356183a010c0c1017203dc74b8dcb1afa085405d864514763c8c6f183ed004a1dcc707887b0bf233d418089150c4a342c3e385170592105c4d383430a4e1d04010820b0b463afc2b7468396aa0a4c3cc864910860114510806b12120bf443d82da8c1f17043a0856f8e4217f207bc9d7069203da009c17f07d610a4472871b0b3e004a29cc0fb142d0a362498b6300aa03045b0850901720adc0da841309c2134c195832f0e360a343cc871915f60a743c086450b6a28ec527876f0721128e30b86d10c1d124e0608b5908fd123658e87fb0d950e9e5ac8b1d0ac223f450a8afb0ec216ac05885f30e0d) (ReplayFast.packedGroup 6 0x1dcc57e8ee31c1e009479182350132372c22989ab03f209747b2827f16c23de409481b71afa00842fb82a5004a00346c884f70e66372c22989ab0bee3d942ac8b5d0a622d8c193838b15fa3b8c791874f0e961d0c67a83990c26266c3c5828f1d2e077c49f88bf048a0a82152c1ab1d2e1c3c3c582a5054222fc77c86d080f32d5427581a7083a01e2152cb5d15fa091643b89a70c7626f433280410712119c122428f8e322d7457e866312e906de4ff8b6283572d7433181ab06e628e40db427f83f21d8c5ae425d83f22d7401b83290ec62d820fcce0f001a364468584f70e662d4c5b182351b96114c4d582b1006e026438c855916ba14c419380b90ee62bf477180251e4616441a286bf045620ac6be81a91452271c27785f7051e3d944768b611ef21b0c276827f052e052412e8cf50f6a08e41cc84011d2e184c28c81df134e1c3c0b5893f0c2e22fc30d889b0c9e0b3c0fc83e108e23be4780428f806e0ca45b088ec846b2d745ac812916b22c740068b5d15fa2d8c3a98e0f1b22342c27b87c5135614d46f085590a6200dc193838b16a602e43b98ee3004a3c8c1a282351afa17dc1478b5d15fa20d2147cb611ef20ca421f86c31eca06a4276827f19ea1154309899b0f16185c77c86d1117e372c6be8b590a6a37842ac8b5d0a623b8c05789811e02229421285d10b960aac74b86630b4e06ac0db837280f3112c03c8b5911d214ca03ccafd16c602544ff8b60806f00346c88d0b09ee1ccc5a980b90ee62d7457e8ee316c6383c7918eab0a6200dc5aa8d7f0526011427581a7083a271c03b87e10b7a1d8c7bc826f0a66372c2c7858b08a6031c3be8129135620441718e971bc60e5c51d8447127e01e43c588bf055a33d42808303114a173446883ba84df04a45ac403796ba14c40068d911a1613dc3998ee31c1e3c8c2ac80371b96114c06389ab04de13c467a87590f9213bc223878b0ec63de43be81291d2e378c14f893f117e0ab428088a51df23c02137ce0f16a62d8c01b80b90b221afc41581a9001a2d8c5ae8b5311da3de450a826f1bc63c8c7718d911a1613dc3998dcb08a626ac2ac828f1afa271c27784470a621dcc2788cf50732037c49f88bf018e1e2c156836f1bc6008c37185cd1df20a921b7c1ab04f2173445284250ba23be42e542a5914a172c13dc5d1084909be57e800d163a089438284c70ff21fec3f980810da506ae38c8b5d156a27d4462824d054900de0128e0f001a364468584f70f8a26ac4a58b5916ba2bf45b18b1d0ea614d46f085310e662d4c3b98ee31e46372c34d86c5088e1e2c0d58b5d0a620094707800d1b22342c27b87c51356252c7718b590a6a1ccc6f08dcb0d361b14223878b15fa2d8c58e87530ab22d4c05c87731e460d146be89c70a8616ec06f893f117e0ab42448b590a6a372c6f085591b22271c2a185bb163a15847558b5d15fa1b8c67a857b01f618f41b7826f006e09ea244c5cd114a1d1c7bc84250ba23be42e541ab8e5a06ac67a86b70b76037c49f80e3117e0ab47bc82a3114a3be478041ab96ba14dc2bd80fb06de06aa212c6f90c42187c2fd82cf03f2174c1f042e39b962d7457e82eb09de33d4381873113f218f417184b6883b2d8c2c8834596c6069c2198344882f02e45b1841716c61b3c32f83eb0689105e5ac828f0cbd10365aa82931046284c42f405780ae17a21fac3f509e616242a944039e02148a178c7b10bfd014e3e8896305e2014a010cde316b236445aa8d7d0042271c3c3423984722d72200c11b00a5030e2c888b9018505165b08ac311c2285411585910a3a24b43958145135222640ae865316a61edc57d878080a701041c4805287f7383c2dd8dcb0a850d861b0818684ff09fc5ae43d996ba2c240068d7d042a1e9c2ac8d910a4a146c67a863d0cfd0f3e6f18dcb0d350ece11581a90e9610d43f78909043a0ac45a9860b040a0dfc1ce8b610d3a1db40c0856b0fee0b121d0cb530c16287c4848629111a23540a9437d96aa1c4c4294377924a16aa1a8c88d0c16142c505854e86272ad418943458b220d42189c345062617cc1e7435f9dc61c3c3a08ee316ba1b442f1873b08bd0d6e5aa85f30f621ae412642ff873213544b788950821020e097822c800f21ac3478b550c0a28640fd8afb0e322ad431684ff0ee2071c533874b0c1a15fc336824d162e077400388fd0752182c4f8891f0a060c642d540078c9a2c5c3a5840d0e322d84213808305fe238c55089b1076621b43d78881000d09361268b54858f072c4b788bf0bbe226c780864f0a460b1a19cca1511fa27d44f543039b220c0c2004335956a18143a785ef16a61d9441543039b22271c35b859306bd0b1e39a82cf058d0b865ac86890e0a257a163cf8d07c207e20d2cb53143e0692160c6170da222fc15082a30b8a22942a18488857316ec0f042358e66383c11a42b59c1e166415c82b50fd626ac34c8de30a361494350870f03c216ec6e5854283c314640ef827503c106de55a862d0d3a17bc0db42bb8c1a0762157c50f0a31095e55e831884a3194c34e424d8be60c0a11cc9f5080508d6362832109b60082100c88f0ea907f6780889b114a0b1a0f0c9b9054106d6503842503c105fe57e863b07de094209dc6ff03321a12005cb590a6a37840058215143a17644f285ed13561a6430886170c36))) (q (ReplayFast.packedGroup 6 0x334051402f8de62d7200dcb6300f200cc10e800d006e034c0448b610826049c0d381bb037a13840088b5d1c1e083c67a890d005e0f3c0988abd0ffa1e54195871b08d606c46f18b5d041e33d40068dcb043a28a46c8890d0dce26ac2ac8d7d0a3614947718447004a252c0448f79112e3c8c00d8ef90a621b2436888bf02f20a8c0d18013114904c60068b5d006e034c044802f143e182c4a2894103721b04226813103120cda098c00d16c62d7401b807901a600cc10e8b610826049c3058a1f128a25040dc8ee31c1e00446c8820f19ea243437389ab0ab2069c6be851b0a4a111c012894b1ef2378c7918dcb0eb63be4298837f0d920afc1918e9710c216ec34040cd81ca03fc066869509722b7c19e40a38e1a00343fe8b610c161b0422681f70e3e013c0ee800308de03f447180a3128613340a582e90b4a11ac51440139d2e004a097c1bb037a138450f860b04521c6c17e800105d21db40ec82bf0f360d343ba412796c6230406bc3150fdd00be5ae8037041e00340698089006608745b184e10022287c305807904561fbc0dd802f157a1ff43ca832b08d628a406b833d0e1a2b7c2d8884113c225e436689ae81af00dc5ae80d7143e0334366860081af01e41158b63043a06ec195846b051200dc5ae80d71102225c57e86d9105a0c2c2d840d796ba00dc0ee83230e4d00be11587ef03762d842b583f5082625144a088e3037227b436081f701fa013c11d8475090611bc2828041025e03443f8846b005e19d442d80f481a3005417485868113287c30583d51586136444c80d712820c8c1f4403381a62d8c2708037143e00343058b5d15fa00cc04481e507de18d40938b61082608940dd82fd0ffa1e9436081bf038625f42c640898066034c5b184e1006e00345ae8089121222643fe87a103120cda044c00d006e01e404480d11ef22d845ae80e701c2117c0758861006600446f18a1f0c16156457e8ee316c6383c0128f231b22083c67a890d0dce26ac4a5813103ce06340d38d7d079e146c36283fb088e037c3c5893f117e0ab415186611d2e063a0c6cb6308262304463832d065602f41418750826300947078011001a36445ae8037041e33d448686e71356252c03c808901a23de407380e108be03ac43080331bc615647718b631e4605fc74b8131034e35f41e7851b0d8a17041fd878b1df21a02098c089006e2d8c03c80d116c2104c460832d06561c6c3f782b103f1049e32f8b5c81a325b45ae408980662d7404480d10de502267718e0f002200346c88b63006e182c50f80d301122d842098225034e35f410a87a70dce26ac2ac8b5d09c200cc09387fd1212083c67a851b0a4a111c012894b079e01e45ae80371ef2034c0088de30c163b8c7078f231df214c436486d1117e0ab41518727114a0afc7808e971b960a7a00dcd7d001a36445ae820f19ea146c755855915fa3b8c79180ff01ca006c22f878b026222fc15682a303be230c4528e970e8226042e6896f060e10f44f789f7094218ac2dd413196ba03fc072845f00363b8c49f8981047228da093ca1f0c162d743d084ad1132062419b408987aa2b0c041c899095900ce01b8b5d11962d8c5ae803700f2034c100860b143e2bf411083d5006618ec098808303020cf456f8736810707a42b5841b143e2d744de87dd0b1a161417a822d11c609f2019c00d16c600dc30580d30cce138450f8b5d15fa00cc48487fd0f420bc410f818d031207740df88c3087a2bac4f789f7071900ce5b1800d006e182c50f80d30836089400881e707aa01e42b583f5045613845ae8afd041e151c28587fd06560bf42358127011207740d8818108ea11f44718441076e12140e4803308760acc12d808284432d7401b807915fa088431d81f90f0220aa110c00d006e287c0698b6316ba01e4100889904420044107856b07ea106c115860b09c22bf42a3850b0ffa0a6419581bb0fe211ac093808903ba0e4c334807a845b22d423a846f098a2632112c2991182142c48484ac831f3be4059413184561fbc15887508113000c3d887ab030211f41668481090611bc12d89fb011204c411641278ad60fd420d822b001a1eb43d58181031e11f436c8289056604bc093422195861f5c53d87a0840323b45b040d3806e2d74465874b03522d8c01b8a1f0c161a7444c89b516c2104c14c850b06fd004601b8b5d15fa089412e800d006e01e43058b5d1332035444c823515fa287c447891d16c2088406982010022077212ec25d16ba00dc4cc87450d390976006899901aa22641008719143e2bf41c9824503ba1d141914245918612ec2ae8846844b08945ae40d3911e1ec419187ab01a6201c4a8422196c6104c270869d086a0884000832d0e3508d60068037123a2d844478b5d1332287c305807915fa08ac11087a9001a223c10082450e52098c3d88234848b2d744cc8899001a080411a8745064508d65ae801103b908865b1841303521d2c34e82990fde2264285813d0b3a0ac41ce88cf044a201439186ac83f3287c3058173034a276c1fe876c83bf2264305871916ba2bf455a86050cc20afc126862d0ac501e6006803716b2287c5ae899900f21d1434e40798402088432b8b1d0ac222643698745064500de5ae8afd16c62d4c05c8037064e01e45ae853116c600dc193800d1b22342c27b873316a6) (q (ReplayFast.packedGroup 6 0xc9c28384630f3e0ca438c807916ba2bf4268829907d610a40e385dd08d6102414e807f0d3a044a02fc0330ec62d72019c037143e00343058b6300220c9c03c8b5d15fa08ac019871911da2d8428384270ad610fc09f8a09014624dc49c890704fa232c31681c700be023a051cb63006e00445ae8079006623b41938b610a0e109c3cf87190456287c0068afd0726028c38c8afd16c22d8c213813f143e0e4c0e38507064e28243cf856b0c160874333805f127a09f40b1886d10e61c744e8838c814703340b1819b1451023e38c8b61027e071c5b18507064e2824231879f0d82058c0fb8a2907e611aa02fc21d0c160e7405b81810d82028c3c2403386522d844764011806e2d745b1801110d2016a008cb5d006e232c008401b862e19e40a9401196ba00cc483862d066e00cc44c89050d3a1c6448386d5030200dc50f860b00f22d7457e822b05b2004431d8781105603244df8833041100465b18b5d006e0034305801b00662424483862d11320f545b08427011e241434e87190daa0b6403c822b004a383c0088d91061e35f410a87a70dce26ac4a58ee311fa3a5c1e785c11ef2060415d8f651d562bf479185d50d82077400180b316c2109c484821d054e0acc01d80b705ee096c134850b14da088c2bc847d092a123c023842d10b6017a059c04f10ee3be429883d907fe1b443a080b2819306944ee86ec8167185c45f89810c3607f2047c71915fa230c25d89ad108e0a6c0e084de8077242423d83b9038e1b04064403380363d940088de31d5601e40068559006e2d7457e8ee31c1e00947918d91041e33d448686e71356252c01d803301ce0384075866108be218474b8067011e081401b408f96c23de40688d7d079e146c36285c107f61e2c06f8617127e22fc15181f1114a139438a406796ba087415881f914760cda019c03b004a383c008800d1b222d7401b820f19ea243437389ab1296006c7b28de31d5601e42ac8ee31e4600cc5b08f7900ce02cc0688d7d0a361494047844702da196451d860d1d2e17543a089810a6205ac49f8617117e0a8c0f888a510ee173447f80d2811f26ac04740d387f625ba068cb63034e035c3cf40b396ba00ec0598a3b066d02ce00680371b223c8c707801100362d741078cf5121a009437389ab129600ec0198f7900ce01e41588d0916c602cc0d38021011d02ce01b800d00362d7401980670c1608742a3850b00f22ee45b08719143e2bf45b1829907d610a4215824508d61b0448187ab141a1c9c191408f9eca3b8c5ae8ef90e4e06ac1918e970f720f92033cb5d0e4e1a7201dc037143e01e45ae8b63045600ec0338b5d0c7606a434e87ef07fa087415889da80cf03345ae863b006e287c1c9800d0e32182c03c8afd043a0ac4333874d0dda1fb457589d113ee21b41c6403b80362d7401b807904560044707803b00ce00340198b610ad62d8c2138f7916ba2bf450f8719072609143608eab1b22083c67a890d0dce26ac1b98e970e4200944a58f651bc6182c2ac8ee31e46087415880b70f56342428581810532023c0d389931afa008428784470e8205ac30b80d10c1a175477c896f0a6202cc1af85cb117e09ea068cf651e463b8c0068d9116ba083c67a890d0dce26ac1588d0916c600cc5b0842715fa287c38c8393048a1b0405b850b0532069c0108447004a252c75583731d2e1c843a0816b0c2e378c6be85590c1608743d581810ad6023c4c9850f0b7e3de47b28eab1dc62d7477c85310e4e02cc3688323117e1ee444d85150b91019e03387ee819b08ac31d8afd0f02066c1444067801a2d8c57e860b143e08ac1c983730e320914360803316c2109c2b580890a1603340d8860d03020774027824308fa023c0018066819b1c9c2fc4089928a25040fb88e301fa013c23a81830c2a12c4262894f108d00ee393869c8067287c04489b50d39006e01b8b5d1196003401b8033112e08740698b6309c2287c03c8b5d15fa006c01d890911321ff40f383d50e1a2d84098841315fa08ac066403b803603ac070886116ba039c22f8033043a00446f18037001a3aac03c85591dc62d8c70780251e4636441078cf5121a1b9c4d5894b01a200ec1ea8b611ef2104c09381a71afa0f3c28d83fb0d8a037c4c1844702da24fc0b588bf02f20a8c4528ef91e0100ee06880251c1e00440068d9116ba00dc1078cf5121a1b9c4d5894b003603ac070886101ce117c31d8033043a034c5b18de300f2156457e8ee31e4605fc74b817516c613841148227025e082417e88c7030a107c01d812282eb1fbc0d38d7d079e146c1fd86c50b82037c3c5893f117e05e41028f79031e0a8a098cb5d0c7605d410489ef13ee20c419b83bf03121132068c01b0066087401b8a1f00f22d7457e8b630456106c3f781bb01a21c3406640d196ba00dc00d820f19ea287c0bf8e9712da0344471827c81a33de47918ee31c1e00440068d91121a1b9c4d580eb01c221845b18033043a01e411587ef034e0f3c3628447004a252c755816d16ba15646f18d7d0a36039c1fd898302d6117c06f893f117e05e420a87d912de173445284250ba23be42e540cd805e0344051c8e304f900be2358a290ce1006e019821d01a62d8c0088037001a01e45ae808916c2104c093801b121223f44838899005e06ec0d38b610826138450f822b0ad6) (ReplayFast.packedGroup 6 0xb405c80bd0ce602fc5a98d090c16287c399804b0f3e0c3c472832b05fa0a6428584fd0a0a167409e81b911c600c45ac8de30dce1064068801b02fa1c6c4d58f65043a0a9c7bc85811b96252c16281691266054c34d809d0d4e008c39e86c502da111c02f85bd16b205f42a08393086215ac554823f11ee055c05382f506962db202fc5e10b76150c4e38d7f073a1d7c0c5404b805a02e45a98a1f001a182c05f8673017a2d8c0d384eb008a0a4c0088b6114622b0c370804b16c200b405c8b530ce62d8c0d38095014610cc3f3404b96b2006c26784330096087444087ef049e0c6c47e82ed0735012e1f68045158602e45a980790dc228c450f860b0ce62bec0d38293013e05a40258a1f090e064a025c66b107201b417a8843108e21142cd403196a6223c0a98723073a200c3d1401b96a6182c484832b0c521c6c46a828b00be087400d849e805b2bec5b181a709d60114149801107da00341088757011e08745b0879f061e00b43058a1f007200c408282d700de01ac14c88430a161d444aa84f4805b00947078b630a6600346c881a7011e2d846e582730f8a26ac4a58b590a6a3de43ab821d1bc2084420e8eab005e3b94022829300220fb47918b531a161dcc29587330d361b140b68447005a3d94025806b108600dc2da80748097383c008802f083a2d8c29981a704221d5c10e808f16c23de43cf8b531a1600b47b28ee5001a36446e582730f8a26ac5ac85351bc21ccc34d86c5088e3aac0b68afb07da011403182930a5600944a58f2305fa00c4046804b01f2046c4d3807b1eca14d46e5800d0e661a6c362802512963b941f68f231b220cec1e5807f0e3201d451c821880ff35fc4e38ef901ed01ee74b87410bfa2c744794039821a1ad435885730f7a13ea01bc7330d361b1467a84ab0d6e269c168402d96b22bec1f68b63034e0114149852b0f3e13ac17983f103320a64016808d009603e401c83ca805b0bf40d0815503d600b45b18afb16b2066401b402d925e00b423784590ab625ac31289a101f100e62ad896a806f2d6458e81670ac21112017cb63034e13ac57e802f064e112c474802f006e2d8c193879f08ee2d82017c045052600441f68b6300fe287c0548869059223ac0178b5916c200e450f88eb09d601141498909065a066c4c485b10366278416e898b0d26079c31684bc807301ec41c82e7078a00e407787cd0e3609b4335836702fa009c0bd823c81532d8c0d384eb016e01fc50f800d0c162bf45b181a7052600441f68909065a0cac1078031016610ac14c850b027a16740dc80c9017219cc054898f019a223c32d8152819b2d64068871b043a20040a985bd033a12da064cb6300fe287c006860b121202cc0d3829300220fb4107803108560a6409e859d0372142c57e84eb008a1b6c29982110eae03c45ac806b043a041432d86eb108607ac14084910fea235a05bc79f099e2d84219802e81672d8c14981a700220fb403f8909041e00c40f3832b065a287c006860b008a2d842dc86290eda235404780b901462d6402f871b093e0a2c10e801a81472d845618a31111e2c6c2d983a0811f2d8c20e8533012a2d6203fcafd16c6069c2758045052600441f68b53017214ac20e86db011e163c2c5841716c2028c5b180b9083a01fc0948b58814704a45ac864902f618cc051804507da233410488f901e20f1c1de80db06c625aa051c07703c60ce442c408f96a602e420e8b630a6609ba03fc2b1056d003e5b1813b001e2d6203dc8fd131101e632082fb11fa255c446405f9586242419583170e360a2c10e812d02a500c6195804505fa00c4449403796c6164402f401180222d5401b8b5d00f22d8c0d384eb0b220d1421984cf1212066a03cc33716ba28ec51c88cb00f500be518833680232d745b1802f10d20cdc008803707de28ec51c807a80232d8c0178bb3002200dc5ae8afd00f201fc04780a311d22d744618b610a0e1c641938afd07d628ec51c844b147a091c2658aa3039a10f445689ef13ee18d4221862d0bf22c5c1df812481472d8c017886916ba0cdc5b18011011e2d84283803700f200bc5d9832716ba0fac51e88cb147228ec36087190c5a04942fc408f96c600bc434847716b901fe5b1802f176621a4008832716ba1384225833680f300445ae8afd00f22d745b1802f10d211da03cc1b716c1019e7c48f8b095e218c24a885b0709017e5b181a708662462019c179054500be5ae8033066e2d740178907006e232c316402f8e3200cc01b8a1f16c60044193807916ba2bf402f8b610652141c3cf846300fe023c27684b501660dcc1b881c71106177417a802f127a09f40088b63006e01e4019805f064e2d843cf850708c601fc04784ed096a06a4059832916ba0dcc38c837115fa071c2ee888305ea00bc4988abd158e287c36081630af221b44398067157a2b1c5ae830b03a6028a033c9e90d261a3c15d895103ba074c0a3892316dd00be0de800d03521c6450f860b16ba2bf40338191019203841f780b70362237c0c0857107e61c6c01740c98d8207740fb85790296253447186d715c902de50f83270eda07643cd87750faa011c4a983610f1902ce01b8a1f147628e43b689e081472d745b180110e3213b42bb886d0e39023e02f8b6116ba0044019826707d60cda033c0670d8202da03fcb630022)))) (q (q (ReplayFast.packedGroup 6 0x4f42ce802d0986234c0af81528093191451d85b515f621fc7bc8de316b200346c88d7d042a2d542ac8a1d0c5e114c4d580c71d563c8c5a98d090eda016c15e89c7004209c47728e970d62111c3c5829f003a15944b788bf00531f3c0144045801a36446be89c716aa156410a8a1d1b9613bc75585351bc2150c2dd89830dc60be458e856115f60a7438283a70baa04aa01ac2cb1e0200d2021c081091900e6469814c806f159478088bf006b148c019403196aa06a45b187f1011a07941f680d5111e287c30587450cae07643b68775024222f2017c64d095226c2016c7190c160dfc34e88790a8d009e484820516c2287c3058b63065a0bf447281e70532142c1bf876d12660944162401b96c60cac19689091d5600346c880031afa08545aa8559143a004470780251e46006c0d98719005a2d646f186e70e3626ac4a5802f176606a40dd84c9098a1fc4046832f06da21f4102869319ea2d84316851b0c8e14940b68031004e02ec00382d504063d9474b80971b9602743a08543036a09d430b803513a2263c44e897b13ee13d4556822f10da0e3201ac87d1c1e36446e5801d1d561d04684820516c2191c67a851b036618b47bc8ef915f6287c305855907da3c8c77285970aca22fc44d861f006e06c4575866d03022c5c23a803511c60b1c4a088770f2a1d4201bcee5036618b443e8cf51df2287c79185f9097a04dc21b82f507a20f7c4e78993058500c65b1890903660cbc3498050805f242400d81b316c60cbc349805100362424006820516c22d8c0168b5915f6287c3058bcd00062d542c883d30d7e109c14c850b07661d442a3402d9212006c50f8afb0726212a00dcb6306560cb44848eab001a36440018d7d042a2d542ac8a1d0c5e383c0128f2316a6342c3b989c70c3a26ac4a58afb0e32006c5d980270f862d646f180210e360ac40b68a291b963be42a18a1506da21f443f800f19ea3de474b82790a1e1d0437d833f0059006e0018b550e322bec0128e0f001a15646c88d7d042a28743178d0b138e18744d5894b16a61dcc5b1832b065a24247558f23003600bc00d87c2805f2d646f18021000a05b46e5829d0a8628541b6887d10fe003c67a8f791d2e09e428787410df60cfc13a8565117e05e428085231df23c02016c2750aca3c0445f802b8a4600a60bc8500804f00445b1832b0fe202340f281bb001a06a457d832d1212000c5aa89cb01860b541018b5905de027450a836d05c215842bf8341045e0e8c0ee81d5039e25241208ac704ad006e0018b550e322bec5a98b6306560cb40068591041a1afc3f7890316b221e4485821d03ea2854197884b0c92057c51c82990c5a1a74285831e801f01cc4938390800b1c6c4cf400396c6000c0d384eb064e003c225886915f62b8a001cb63001e21a40d384eb008a0a4c00883ed000a02e405e8673017e09dc1368b530c16287c00d80b916a6287c33983ed16c6000c1f380fb0cd6079c1e184f88007003405c8b53143e182c1368277017e19cc05e8b6310d2069c275804505260fb401488e500062d8c339832e800718cc2858079006e2d64025866b0dbe27140a8817d16b21c6457d817b009e090c01384a503b6024c4a180030ece082426587e880532d8c4348b61146222c200dc07703c61f8400d832f16c5006e57d801b11ca18cc285804b0cd621640f38069012200a401580390c8e013a015c0ed0f9a20840264029822a2d6200dcb61146222c2002cb63001e21a40d384eb008a0a4c00883ed001a006c0028a1f005600c403b81e30fc200a41f3867d0c82216402180910a5603e4099881b043a1e64113802f02c2018402e402996c613ac02280310fc216f40d3829303c601dc016801b000a00ac50f860b15f600441f680f1035e103401488fd0092076c1ab895701420c5c2ce8351051a0fac31c836c80732d4c305888f02e200e2025ca1f121e0e7a01bcb53143e182c44780d50b6a19440b8869d126500c65b18005006203ec0078869144d00c60028b63001e21a40088293008a0b5c57d85b515c6209c51d8330805f08a42f48249049d00ae5b1800f10d21f0c5ac4005803600b457d8eab16c6003c2c58869005e3b940d384eb008a0a4c00883ed1c1e3c8c0068d9116a6342c3b9852b0e6613dc0188f790096372c0bd8453018e26ac02f8de30d360014016801b1c1e00440178ee5001e2d8c43480311ef2012c02f8de302f6162c2c78649005603ec50b402b96c613ac31984fd001a364468584f70e66372c22989ab018e0fb4149804516a614ac3b98afb1d563c8c67a80f105ae1d64175811f023a25ac104816d088e104412a80371eca0bcc17d855b0156056c01540059afe01dc0f187e1138e21642de800502da111c0cf864919ea12ac07882d7026a18cc18189a7023a25ac2d483dd0bc209540558f6480bf003c5b188690f85012e3e18b5880632d8c0078869146222c200dcb63001e21a400d890903660994349805080372d8c195832d001e21a45a9801b0f862d62016cb63001e21a45b08a311161006e38d876a801f2d8c0d384eb00222bec00d832708ae0d4c007879f16c2023c5b181a709d60c9c22580bd064e069c275804505260fb41b483810dbe219c1ab886505ea01b401f884280372bec0178ee516c6069c2758045052600441f68e0f004a3c8c0068d911d56) (q (ReplayFast.packedGroup 6 0x2d645b1806b076e056426b896b08da20dc507407796c22c640a2407584361092021c1a90fe61fe4021404f92b22d4a016c29d00062d5438c8afb0f022d6402e822b1bc6383c0068d911afa08542ac8a1d0c5e372c22989ab00363aac0088b531a12271c010854302da00b40d4825b00be23f448289071d2e01bc3a0856b009e18c435486d50972113a027c1b5001a000c5aa8b5300de34246f18b591b9635f47078d9119ea0074008800300be241c4828b55009e01b47bc404f96c600445ac8afb0f023be47558e0f001a36440018d7d042a2d542ac8a1d0c5e372c22989ab004205b4063898304ea3c8c0dd81bd0b2202ec7b2861704560b542b5842700be23f474b8907120a096c0d4829d0e3221e46f1806311321b54316860d0302175402788770c360b1a037c85116c101b61ea840480c73be40498a15001a000c5aa85591afa00441f68b631e4636440f286350ca61fc477282e705ca161c16183d111c6264c4e489b080bf096c5b181bb037a00340d4860b053a2d5438c887915f613045ac822b0b222854102839316c2109c2b580bb0212058c285859d0a8e06b441f89d90eee0222016cb530c162d5438c887916c6164457d83d3005a2414483805f0e961a743b6806280bf2d4c3058b630b2228540368b63084e230402f406d914e2d82016cb5316c608145b084270059018e329888a80bf2d545b184270f3a26741dc81590aee042c4a1405d9bc62d64707800d1b22000c6be821516aa156450e862f1b96114c4d5829d0e322bec00d8eab00220fb45b1805d04c2097c3c088c901262d843ce84e109da0e4402386af01ea33d428d875b09de05b402f8447067e3b9400e85bb0d7a264408d82531106179c316405f9b9600345aa85591b2235f410a8a1d15f61e0438c829d16c6097c13088c916c21e7427683910d5e33d428d84ef09c23d947bc887916b2089c6f1862f08a626ac0638f231df2018c08c805f10ee1d3c3a580f71dca1af43e5406380de241c03a405d801a2d8c0018d911afa08545aa8559143a0f3c6f18b591c1e18bc6e584531356006c75580111df2017403182b10fde06a40dd806d11fa241c74b872100ee285c5aa407799ea017c28d875b0a5206d2031cafb1c1e0044001801b001a2d8c6c88d7d042a2d542ac8a1d079e23247bc8b61053a1c6443c87811df201746f18b590c5e372c22989ab018e3aac7918b531a12271c010854302da018c47e8905120e3a5c3a081b50c0e01dc0498291052a0a741f68b6304b60acc3ce84e109da0f047b283910da2011c35788bf01ea0a847c48f8b015a218a03bc7ef035201a400e88cd01d2103c77288250f723d9407b40639d56383c0068d91000635f410a8b550ab228743178dcb08a626ac684802102da2d4c57d88c91ef20a7438c88790f0200441e7805d1bc62d640638063001a2d5457d88c916c21e0414e8b63043a096c324802c80c71fbc0d480630d620432031c01d067e018a03aceab001a36446be821516aa156450e862f1b96114c4d58afb0f021c6414e8b6309da0e443578cf50a3613bc0b684e11eca23247bc88791bc62d640638a151e462d4c00e898300de241403a874b0d3a1db431a87c11dca21dc2f040759eca2d8c276887916aa05642bb81491d821b043dc85fd038e203c772406f80c22d4a02fc00d1b2235f410a8b550ab228743178dcb08a626ac755806d11fa3a5c3908907120a1dcc57d88c91ef21e04049829d0e3221e46f180c71e4633d428d875b09de1d04303805f1b96378c0068cf50eb635f46c8851b16b20a745aa83ed16c63c8c2dd82170fa223fc36880b510ee22fc1508f65104a263402382530f621f6a02fc06900be342c77286fb0a62159437a406d8ee60a745aa871910f22bec3c0800d1b2235f410a8559143a18bc6e58453135628540358cf50a3601b427784471dca263c1b6406d95f623247bc8de316b236446be821516aa156450e862f08a626ac0638719142a3aac791851b09de05b40308d0b0732260c303805f1dca14c44c786d1117e05e415188a51e020be43718279004602140588783062501ae35886a313d101a6755874115f623247bc8b550e3221e402f8ee50a62232c40786d1057622fc2ea817908f20a8a031c60b142a3aac5aa8f231306181c02f8ee50e4e14c44c786d10afa22fc3b68179054628ec30688a50baa0c4c7808e9712de0be202fc0df00be159478080ff01ca22fc19981790ded018613285b50c8a28ec3b6405f81be159478088bf02f20a8c4528f0d1e1e273c0d18e9700b101766f18b59001a36446be821516aa156450e862f1b96114c4d58291052a0a7438c8afb1d562d8c791858f10fe3de4474878100ba1dcc0258d0b138e00842a1816d009a23f44838e97142e203c3a08cf51dca06d40f9850f00a9017657d88e9147616d443f8f7916c6163c6f18b59001a36446be821516aa156450e862f1b96114c4d580c705220a547558f2316a6342402d85f9057a271c0108ee5120e3a5c2d18259142e007402a404d942a3aac5aa85591afa3c8c6c8836d10fa003c4c78cf51d2e3b940f9850f0b820152025cafb11d228ec2da887f1ef22d8c2c782150ab228743178453018e3aac791805b0bf20af477289071d2e17041ff8a1719ea146c277829f00aa159478082170d2d00b65a9860b15f628545b1840b0772) (ReplayFast.packedGroup 6 0x156450e801107da2d8c70780251e462d646f183cf0dce26ac4a580330ee6372c4648f79008a21c4439886d19ea0c0448a851b0eb613bc0b6802317663be4009800d16aa15646c88d7d042a28744388cf50a3613bc1f683010eb621b44398afb11923de43b98eab1e461f4c6fc85bb13060cfc13a802b1a16018447e89071d2e3aac38b805116222c5c31a866f1dca25bc165829f005100ae10a8a1d0a3613bc75589830dc6012417c854b0069004e00988fd120e3a5c3a081b504ea00ac41380508057342c13c803680273be400681a91d562d542ac8d911afa085450e851b09de05b44d380611a16143c4c1833f1d5600345aa85591b2235f410a8a1d09de05b4012894b04ea2bec4648f79142a2d8c79186450e2e0db45888b170cde072c10588bf1eca05e4280804d149e2d5438c8f230af2017c3d883bf02060c2c4f888a51dca004a011ceab1c1e00346c880031afa08545aa8559143a1b9c4d58b5916c600cc6e5804510e233d428d84ef02da00b400883ed122a0c044d38de30eb621b44398afb11923de45b08773004a252c791840911d21d4c51d802300062d54022886d005a2d8c5ac803315f610243a98b1710e62c443378eab1c1e00346c88d7d042a156450e86e71356372c4388cf50a3613bc0b688c91ef21dcc012894b1bc63c8c3e980431bf2342c27486e3015e0cfc17c82751df23c04165802a8047008c50880608047342c2878983067e09d401188fd1d2e09e437d8565117e05e428085231df23c02011c01116b2372c006800316aa15646c88d7d042a2874707851b09de3aac37389ab02da1dcc6f1850f067e00944a5898304ea2c5c588866f00363c8c1b68ef90396082c45f8f6502f21404146850b0046085450e851b09de3aac287898301ce03841998253093900de37d80368047008c17c840280472d542ac8d7d1b2209e437180230161013602380731049011657d802d16c62d6401982b1051223245b0822900062d5438c8a15003600441f68879121601345d981a9037a1fc4472800105ce012c1c887db008a2acc3bc86c10c121b54469815d136227041ac404d805a2d8c5ac803300062d5438c890b01262bec4648f790ee60094707800d1b2235f410a8559143a1b9c4d5894b079e378c755801107da3c8c204858f0b1623a40218d0b004205b402688fd120e3a5c50b880f0e8233d40798ee5061209d4287811d1df20152026cb630812162c2c787731c1e0db44f1811d1df20132025c0930d5e170a022cb550e320e443ed881305360d52021cb6316b200b4204858b0066372c00680031b2235f410a8b550ab228741e78de3142a0044707814f13ce278c08e8ef9009500ce0018b55008a21c45b18b5900863be40068bb31d56383c6c88d7d042a156450e86e713563424010816d16a600944a583cf1bc63c8c6e5801d13060cfc13a806b120e01dc47e8e9716aa21c46c88d7d003a33d457d88c91ef234244e385590fa637e402480690c6a3b9414f85651e0222fc02c803280ef209c028406b80c22d4a034c90700a1017e5aa8aad0f6615e202ec87119ea21cc4b487690939012607380e10b2618ec19986e31dca1b4417c86e4808b2d8c0218ef903522ecc0018e0f1d5600346c88d7d042a2d542ac8a1d0dce26ac684802102da271c5a980251296378c5ac87191e46372c4858543008a23f448289071d2e1d040da827500d2007431886af0d521a8c36a87db0eee027a022c06116a5010e0068b53000636446be821516aa156450e83cf16b200b457d8a1500220fb4707840911d216d40308a3b0eda22644f3895b07de0f0c33d89e30bb61bc409c854b06ea372c024402f96a6182c50a802f074a0692016c00316aa1c6457d8a15003600445b18e0f001a0a7414a8291005a2c7406a8781098221e43a9881d0f8601743b9805f008601145b181bd03760b540d481f5084e2bec58e875316aa035450a888f00d622640f287f10c4e190a035c60b16aa1c6457d8b630726151c285853d02c501166858ef911da3de40228cf5110e226403540459e4600346c88d7d042a2d542ac8a1d0c5e372c22989ab1d560a741d38e970e421c6443c8afb0ec2175429a8de10d361b143a08a07018e09d44e385430b7625bc17c8565117e05e4022852300e9017e5b181f5084e024c58e829d16aa0fb43ce840b133a13742828391008e1abc07a811f12d6036c2b3855106ba26cc11788d311b2195434e85d680bb2d5406a8b530e8a013a016cb6316b2017403b8eab1c1e00346c880031afa08545aa8559143a18bc6e58453135601e45b1805d00222d642c8802d0d7e06f41588311010e1fc42348001142a006c001805f11fa241c03d8b63037a0b54173858711c62d6411585910a9a00040d48afb0f020a745aa871910f21304148829507da15ac05d82e500fe024c5aa871915f62d8c31a865307060f444d88adf07b61c040b1407f8daa18b40c08163048612c411b407b96c205bc20240799a1600840b68de3138e150c5b1805d00222d642c8802d0d7e06f4158831105aa021c3f882e708d2161c471822b0a9a00040d4877315f61e0414e871910f213040638295142a006c1f68f230ad602ec1728f651df201e447e89071d2e1d040da82750c2e01ec35e8985063a1b5203dcee500f63de423983b480f70b0c67a80e90d5e23ea03cc8e30126))) (q (ReplayFast.packedGroup 6 0x19cc01180270002005c173801511ba238c00d81a904d200ac06284df005e0034008800316aa001c0048b5916c215ac00c8f651e463aac05c8d091c1e00845a9860b0ce600ac0098e970e8215646c88d7d042a287431789c70c3a26ac0b680251296378c5b180bf0b2202f42348023004e005c6e58543036a09d430b82e7172e1c641158afb0002005446e88e3003600b467a8f79005100be24586d50c5a1c7c0c084b9097610ec1e68619072900ae00380b916a600340018b550ce600245ac822b16c215ac008801916c616445cb8719017a02fc2348afb0046009c00082e7002a005c46e88e3003606a4134802b1b963be47b28f791d56383c2ac8d911afa085450e862f1a12271c30e89ab004205b46f1802512963c8c5638abd05361e543bf81b10af2088c2bb8cf5003a25a44c1833f071e185c0178899112200a2017c67304c900ae5a9860b1116194c25c81b1107900a61f780630cf5006e5a98a1f0c162d8c14c828b077204f410e80c511160694329848b0d3a18b401d4019845602f45b180bf08d2164405c8423002a008c0134009800e0454071800d00062d5400380b91c1e15646c88d7d042a28743178d09138e18744d580210012006c5aa871915f63d947558025129602e45a98a1f0ce63c8c4f389e110d621fc4838e971ef2014402d871715c60fbc4ad8ee516222c5c0e88ef900323e2c0a187b9148e0c640a3839080372d4c5b08f791df22d547b2800d004235f400d84391d2d006e0068d91138e15646f18dcb0a863aac10a8a1d0c5e18744d5816d004a252c7918741036a09d401486171dca14c400d86d119ea22fc15082a3126a00aa016cb550e322bec5a98a1f0ce62d8c43880fb019e0f0c0ff862d0962058a015c6c7114900a63a0816d04ea00647c48f8b0e7a125c24c8aa7116e274c160402781722d4c50f860b017e19cc05e846b0fe21c6c0f387ef077208744ef802f1116194c34e808280472d4c5b1832b0fe21c6c01387ee80130034001800701723424707802116b22d4c05f80bd1afa2d540088b63083e008c014882f000200240088eab001a000c00380b91a12383c0108b530c1619cc5b184e116aa35f401180bd16b202fc20f80290ffa004c74b87410ab2364410a8a1d0c5e271c30e89ab02da00944a582f3019e33d441280cb1a3e0c2413a863307e23c8c5b08f791df2141427e8dcb1bc616fc5ac8eab05fe00da014cb5316c60cac3f88127004f08740134023817a02fc5b1841f09c20fc41798eab001a15646c88215143a18bc05c8d09138e18744d5816d004a252c5a98a1f0ce60fb419789e110d618cc48289071d2e033c41288490e8233d406580a51a3e0c2413a802307aa1012011cdcb1bc616fc5b1858f16b23aac79182ff0df6159445f8f2302f23de4280805b0a25006e31e885c8027287c203400b853a1c64407888315f626443c04009875601b2003c01b001a36440018d7d042a2d542ac8a1d0c5e00445b18e0f005a004c0058007163a0354004859110562d4c3a2804e801337843e2856113562d8c00681a9037a06ec0fa842700622d5406a802300663be4012894b0a6a164457d8eab1b2235f410a8559143a0fb47918dcb0d361b140b6865b09ea1ef42ea88ed03ba33d41808f7912921d6c43b850b158e2af414d85bb0a7a25a41ad8983067e3d941c78e970c2e186c1634007802600445b1800b037a06ec16a800d0b2200b40018b550e32006c7558d911afa08542ac8a1d1c1e00947918b591bc61b9c415822b13562d4c68482890cea252c010821d056605b40158b5516a600340d4860b0cce342450a83ed009605cc0378dcb001a2d542ac8d911afa08ac5b181bd03760b540d48591142a3aac79184270c7e02ec2b584490aaa3d9477c88a9006a21c43e982851bf2260c19f82750396185c45f800916aa21c467a887316c63aac2ac8d7d1e462c4458b8b19000e1da402e8f791d2e01d2004c75d1ef2226c4c38009005100d63058b550e322d8c40983910fb618cc559829b0f5e1b0438088d3037e07bc1c68442805723b45b08f79084e18fc05d856b0892155416f8f651df2372c4548871050a260c19f82750396185c45f889b130e00ac014403396aa0034360842705aa164438c83ed0126012c3ed857910e213b455a829b0ada0c040798541129213f408f896b023a07742b3855103da273405a808a80632d5406a8b53009e0004482803080572c5c004cac7001100a6755898316aa21b443982131eca2bec5b18f23106a001c7bc8e97058d002e5b180130b2200b40018b550e322bec50a801b1d5600346c88d7d042a156450e862f0022383c0128f2308120a1c210854516b237843e2821d14360f2411982310a920c8429a8b1d01aa07d44a583af099e102c4ce83b902da372c0b28f6509ce14142db80b10baa3a5c3a08a0704ea185c0148b630a0a139c5aa821d16b22c7457d81651b9614ec38c800d0ab235f41f68f231b22024c025839110e221cc43687d305ae03cc2d78521068e01f47bc8b531a160f2c10983e30ee63be4005402989ea1ef4388887310da33d43ad85bb12de0be42b288bf0052180c4a486b31ef2226c4c389df009e1a743b982a90f12084c685864f0b9e0b3c29184a68053081c011cb1d142a234c01c86bb1131004e3e1802d00062d5457d801b1d5600346c88d7d042a) (q (ReplayFast.packedGroup 6 0x2d640018b5506521c6457d8b5300122ad40fd8639007e23dc4d68917124a16ac572829d10da074c20481a9049a017c1be838d061a0774374858280130094707800d1b22000c6be821516aa156450e86e71356342401085f7138e2d4c5b1800716c2141c19380051bc62d6419487191eca3de41c5801107da3c8c74b86a1001221c433e800b09da134440f81a9081e28640ff87b9001e146400985bb1b96150a005c00316aa00244388e0f001a36446be82150ab2287437389ab1a12008474b86a1004a17dc4e38b5316c6001c5b08507064e00142318001085211ac1f58de316b20ca438c8f651ef200441f68f23135a220c1c882f50be217ac3ea88af10c21c5425a84090016372c77285430a1a0ae200bc377007d00567c4806708ba010422d40138fa223fc16989628013383c0068d91000635f410a8b550ab2287437389ab1a12008474b86a1004a17dc5a98b63000e2d8419380050002378c194871915f63d947bc838b00220fb47918cf5001213b45568ab3103e3be450c8013140e072c0078275117e3e247c5873d126a185c1518aa7093222dc45289d31e02171c6e582aa801333d4707800d1b22000c6be821516aa156450e86e7135634240108e970d4200942fb8b5316c6001c5b08507064e00142318001085211ac1f58de316b20ca438c8f651ef20e2c00883ed1e4626b444189a305ea1f540048ef919ea3a5c6848b5316aa1c6400685591afa364414e83911b96011c00e80650a32264c4e98a070396003c13a82ab117e3e2439e86170bbe1182004c409035212d4004881f001e264c15740138a32143c6908d1f0d5609ac4c986f1071a03fc46981c506f61192000c0051c1e00346c880031afa08545aa8559143a1b9c4d58de3000e2d8419487191eca2d8c2838f79064e0e2c00883ed004a3c8c133813f0532282400087730172372c0098dcb01722d8c5b08b5506521c6401180191d2e18141a480148027342c4e380210a8617dc00985f5049a006c00680211b2235f410a8b550ab2287437389ab19ea0e643098de316b21c640048253015e003a009c025001a36446be821516aa156450e86e7135617dc5ac8b6106521c647b28f7916c60c9c1c583ed1e463a5c00c86a110e2103c11185750f6a019402984010b761c54013400196a62d8c0088b6116b2001c283800505320c9c504832900062d5409f826708c61c6457d80010bea181447e8349049a00542358107060a18e449081870c5a005c532400180062d8c0088b61000e141c002829916a60c9c194846307da3a5c00f867308d60b9c3ea802d19ea001c5b08001001a2d8c5ac8507000a0c9c504800316aa0ca438c8f651ef236446be82150ab22874791864711de0fcc49c890703020ec436a871504a6232c009401f9d2e2d8c0088b6116b2001c283800505322d4c50c81bd064e2824194800316aa04fc2318e0f001a36446be82150ab2287437389ab1bc63de41f68f230c8e007c5a9868f0d26014200fc8ef120e01440f288cb0786194c4ad85a103ae3b9467a89c3060a04e4378892b04a60dd46e5801e804f1464007402396aa1c6443883910d5e217200cc00d1b2235f410a8b550ab2287437389ab004a1a6405c8de316b20fb467a851b0eb61494350801900371004501891480332d845b18379017213742738b5506521c647b28f7907160fb47918009001e14642dd8451049610444b183d7070d005e1f7877a802b169c57d8015122224a431c87650c5a0b5c33d40158d1e1db431686d512a224ec0c08571124a0fcc3b282db0fe1004e77282b4801f3be450381cb04ea0d0a004cb55134e1c5404887b10af20a5c2e1400596c62ecc5ac800316aa001c5b083290e322bec19380090172015c1588015001e0fac259842911ca167c002871b0136044403880d90c720ea2007c0251c1e00346c880031afa08545aa8559143a1b9c4d580151a1600842fb8b5900121dcc6f180070022285400c8a1516c62ecc0018b55000e2d842838329064e28f40128e0f001a36446be82150ab2287437389ab002a342c01085f716b202640048dcb00ae02e43b9871915f600441f6801719ea0e6430980130752003c490829d14ca001448a8753085a147a00cc55f13c23a5c48386a1142e1eec009ce970a32004a00bcb5510e21a941c8401396c63be45b08507064e18cc26e80990172162c2c783291eca3de41c583ed1e46281c0e58275117e185c15080131f123e2c43b89a71dca036c24a89bd0082043c3ea83f705ea1a4437e401596c62d8432480091b96000c00380111c1e00346c88d7d042a2d542ac8a1d0dce26ac0128b6106522d8c283832708723a5c34c8ef90c66137450c8b590b16163c6f18f651ef20e2c791814f11de24dc4838a1719ea014402d851b0eb6194c772852513621c3c12c86a10c2e004c28c85bb08a2092c4a3841080132d4c707801100062d546be80071a1200340108ef900121a3c3498050801323bc6c882150ab2287437389ab16c20ca421c8e970d4200942fb89c71bc62d647b28f7907163c8c483805100b60f0c772870f04b2185c6e5801d0a32078447a81cb0011004e0e589810bfa00267c48f8b0e7a3c0445f8499116e1c92003c007022a1d74006801100062d54003800916b22d842b5801915f608ac05e8b63017e11a438c859101722d4c50f860b172e) (ReplayFast.packedGroup 4 0x5ad8b57007a21440018b5500222d8c00087190b22001c19383ed16c20ca428386c3087e0c942138a2f08c613b427384dd03521fc41068afb05aa11ac04682030892027400280d5163a0024101809d16c2109c060852f0682175c14440098ac2002c00689c310e21a2c51c8162800b00445b18001000e2d8419283270b2210fc3f8808d03ca141c231846b06522bec0d486c309da000c5aa871907da2d640618b530046001419a8349049a18b4077829d032900165b18591064e2d84517850708c60c9421f87f108d60834101852f05aa025c2b581e506522bec36184ed084e0fb4004842f11060bd43ea8004801b047c08e8101102a159c1fc400b963a15845a9888f143205041d64005885a0012004ca3b11320e4a002cb610e72061c0bb81968003038c23f800716c20ca45b18507064e00346c880031afa08545aa8559143a00447078b59079e0014231800107d610a4235800900ae0ac4141871b1b9612d433a87b71452005c14a8b5916c22d8c02b88e5013610a438d82b106f200346c88d7d042a2d542ac8a1d0dce26ac6f183291eca3de4193838b07da00947918e97103e1a6400986c50d42005400785190b761d6c67a80e901ba0d3c1b58365022d00265b1800716c2141c193800508c60004214846b07d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408042008848000040480000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408042008848000040480000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408042008848000040480000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 178, 186, 207, 210, 215, 219, 229, 234, 243, 250] 0x408042008848000040480000000000000000000044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
