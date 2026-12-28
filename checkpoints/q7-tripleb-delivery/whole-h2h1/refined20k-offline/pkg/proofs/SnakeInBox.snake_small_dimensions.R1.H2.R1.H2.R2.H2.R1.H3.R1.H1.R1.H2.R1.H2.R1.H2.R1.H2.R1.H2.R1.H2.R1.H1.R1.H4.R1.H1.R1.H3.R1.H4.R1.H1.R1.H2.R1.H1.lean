import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1181c7)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x79072)) (.fork (leaf 0x1da2f4568a5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c668cb)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1d6394718c3)) (.fork (leaf 0x104a07) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107147) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e434839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239434865)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc56831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb355f2bc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c434831) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec5582b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b859)) (.fork (leaf 0xee1cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c45788f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13583a))) (.fork (.fork (leaf 0x101153) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1822c457891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x109159) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1161a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d63346588b)) (.fork (leaf 0x10a169) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10815f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a472869)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10c147) (leaf 0x5602c)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x101147) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43b839) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce19431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2cc52835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc56891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6a054)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x118629450))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e195) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043e879) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc48831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6565234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x20220438841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45282d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b63346588b)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d6394718a3)) (.fork (leaf 0x10817b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10415f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10a131) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x109147) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c61847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2b44688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1ac32863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61d439863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1da1b42682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19626c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f851) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c428831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6704e)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea39452865)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x118a2f)) (.fork (leaf 0xd619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x2022043f879) (leaf 0x1358ba))) (.fork (.fork (leaf 0x103153) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1822c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d64234)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ba1742681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x20238460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x120810))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd619c32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459833) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea394628a5)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12222408809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae31c61847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1622bc54831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235462855)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x104159) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d18f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0x104147) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xea1541a815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3d85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x10716d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10e1bd)) (.fork (leaf 0x1021842e859) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x73066)) (.fork (leaf 0x17a2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1171a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x115195) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x109153) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16e2cc53837) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0440341e983d22c72228c56b0aad113e4b9895c870f2c6c1c38b7d070511364508a36870f0e1c58d444b853e165204fc09f162d10de2a98b20886b0cc41968228877b0cd41de442382e611c2210cb210f32107e55c8a9e883b2c5c0b382688837094c35986fd0d55106643a8922882f24a45e9892688272b54491440f936226cc11543f995aa2c821fbc43907eb16042a743f392da25d459643e78b062c5a1dfc931077d0f2e4b38961165907a60f4890b077f24d411c43bd866608a21ddcb170b020ebe04e825e87571b4c4d986aa8743047408f823687372c5c1348b6504c90e0604e8b1686f7236458d41e9963a241c0f4890a86ef0ed41d9822886af0e341c9823686a33f447f042bf857e382a1a7c2bf1c110d2615f8e06868f0afc7024345857e380a07dc0fb1a350cde07d8d18865703ec68b432981f63452193c0fb1a250aa61548d0c864b0aa4685432385523422190c2a91a0d0c7e1548d0485570aac677431d855633b218dc2ab19d50c661558ce8862f0aac673431585a23232189c2d119150c2e1688c8886130b4464342f9833a31aa164c2c918b50bce1648c5885970b2c62642d58596312a15ecc3d05aa0af461742e985aa30aa171cb0f0cb10b76585863a85b72c3418542d9961a0c2216bcb0905e5056e584815a85a71d945cf8762859f1da435c872e812b025411442c7822a2c4a162ce1f10fa388215fcdff0002380215dc08700fd0ad64da89b7045506f60de87308557338c1298ce48553340468181758db62c5c0ba8b1e833f33c45ae8cf281f7343c12e8d1081db32dc0768cb88017002c6648cb71972067c00582c105a2332407d8c7d191a327c0058ccb194e32c20cfcc9116ad03ee65c8cb718e62d4c63a400b85ae03ec1688c8f058232041678c71059231840cf82ab056a0aec15f82a900163f7c7ee8bf08017002c5ff42a98552303215fc2c5182d0aee15f8c24856b0aec61a42ab855631120cfc2c718a503ee16882c1033a0b241658ca3194a32446468c7d18fe31cc63a8c6d18b6313407d82bd056a30b46178c29183a067c60d40fb987a30dc61c80fb05a50b5e6538cb485ab0b5460c824d18350b5615a8c1c85a71a0c58942d19906095c64242c1833a0b3c637419d85a20b4c16082bd056a30fc6208c39185a30bc6148c1d033a306a169c2cb189d0b461648c5c859f0b3c16582c718a10b3e1648c5e8597311c0018c48859331541278c56858f0aac1608c4285570aec1558c3285770afc15d8c22857f0b1415f8c14858b0b141638fdd1fb62fba163c00b17f90b161548c0a85830aac15e8c3085570aec1558c2085770afc15d8c12857f0afc1608fdb1fb22fb2160c00b17f50afe1548c08857b0aac15a8c1e85570aec1558c1085770aec15e8fd91fae2faa15ec00b17f10aee1548c06856b0aac60782b505763f547e98be68577002c5fa42b58552300a155c2ab056a3f5c7ea8be8856b002c5fb42ab980a0aa65868c0080172c245f9400980122e6400542a780122e5c005429f80122e54005429580122e4c005428b80122e24005400780122ddc0054005800a2cf4003425d800a2cec0034257800a2ce40034003800a2cdc003400180022cd4001425380022ccc001424f80022cc4001424d80022cbc0014239961e2c2c5944237961a2c24593422b96162c3c592422996122c34591422595da002a109ca8900150846448800683ff223400341fb9116001a0f4c889000d0796425800283c3211c00141db908a000a0ecc6ef000d075e375800683ab1b9400341cf8d4e000a0e5c6a3000506fe33480068377199c00341b98cca001a0dac663000d06ce32e80068363186c00341af8c2e001a0d1c5eb000506862f28002833f1784001419d8bbe000a0c9c0070bba00120c4c0070bb600120c3c0070bb200120c2c0070bae00120c1c0070baa00120c0c0070ba600120bfc0030ba200020bec0030b9e00020bdc0030b9a00020bcc0030b9600020bbc0030b9200020b7c0030b8e00020aec5b3001105362d58008827f1694004413d8b22002209dc58d001104e62c58008826f162400441358a360022099c519001104be2898008825b1444004412988320022093c3290009043e1938004821b0c94002410b86460012084c3210009041e18f800482070c7400240ff8636001207cc319000903ce18b800481a30b7400040cf85b60002065c2d90001032616b8000818f0b5400040bd85a6000205dc2d1000102e61678000816f0b2c00440b585920022059c2c7001102c60c48004815f061c00240ad830a0012055c183000902a60c08004814f05fc00240a582fa0012051c17b000902860bc8004813305dc0024095827e000203ec13d000101ee09c800080f304dc0004077817a001203ac0bb000901ce05c800480df02dc002406d816a0012035c0b3000901a6058800480cf02bc002406581560012031c07d0001018603c800080bf01d4000405d80e6000202dc06f000901560368004806301ac002402f80d20012016c065000900ae0188000805300bc000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa2c212466b849e01fa06ec0dd1621039e0738b1081bf037c58840e181c22c42072c0e5162119a6126803288e711cc58f447b88f62c7a23cc479163d11de23b8b1e831709740c5451d852a1472333c1c5162901c600180708383070458a4665838e2c52331c2530d55098e1318b1684cb099458b426184c22c5a166c0070599099e1338b168cc31cb458a465f8e4e2c5232ec72f162919663948b148caf0a9c57c438987122c6a1bfc37f163519560048b028ca72a745904651900e2c62322caa5164116e65508b208aa32a7c590411382262c4a088c1111625123e2a88b20891300242dc431b8912123c595430b962a1be4527872c85970c6c1858cd719b2333c6668ca7162204945898cb7197a32ac1658c910cf10c2e1858cb70c8a2c446538cab05963244062458d9d86163476241c383862c52327c339067608a2209c3050606104c58f464d9aa21dc46a94433886608a2230c05b005a118208bc1171625192e535864994762f5c51946198c3230ea185c30b198118363068fa48c8f18347d146458616330a303c60718cd17fe2ff8c768c87010402d835c8b8309c4137823705da17041b1463b9efe3e0431d8509163d19061218b5f048d18fe28284f5165518ee7bf8a6d1f0118e673983951ce918de76189371d8918ce1ad810706b918be3be820d0472001411b462d9bca0b446f1462b9b66365c6c746299ce6238c73a45039622037c5aa80dc89fb140c58d8a7b09fa2c7a313c17308f118961b1862396820d7a310ca4b0bf1187e0b88b168c3b2ac45568b2c8c3729cc2df8a328a1f24cc4978b2c87eb0fd459044758c720e1658880e71682038a189cb1704da099a17cc5010322133a16dc6fd0e0a08aa168c83116310b062878b20855703ac2ca42a9962a03ac14d81c2833f0fac49b8b1c833b0e1458d41598e2a1c5c11540fb88ea2c7a076c7110e1208aa075c1590d822c52066cb1b163e11e4238810310f60b6a005c19f0c3603ec15482c919fe0aac18982f90016067416082d119be33346708c91194e03ac6488ccd18c6033458840eb98d631fc0768c91199e33346398c7501d61a0458940ed991a31ec6458ca1196203b466242f985f2326c6538cae8627329c1898cb1198e002c670461b8c0634a20cfcd3d1a76186c695819f1a59186e1648cfb064a0cdc18ec6031a4d0b2618e861b0616331c16483131965186e66e830b198232dc65c8cdb199e2d64666430b8592329c65742cb857a325a164c2bd05f2327215ec30b0c36187416482cb0c320af230ec60718d1186e2ff8c788c3318645898c390c1230da30ccc3700b230e230bcdf1000e37ca30ace2d000a38ba309ce3b116a38f2308ceff12f23bf2307c60f1eea296c7bb460f962a3dd42758f768c1b3e842b78f9e8c173f041538fc2862b3f240048fca86270be465083150bfe0b0463e42f98626182c30382f88c1717fc63d460798c62c440498c648c07347458c87191a3d0b163018e211c3e0b141838b1e8c072c6c70f887b1c41097e12f8b168bff31cc04f8c748bfb39b47408e831ce639d47338b851cb917ee42f890e8bf328ec5ed8a348bef05d404f825e8be32c7c214848708e917be7a9848d1ea917b64f18bcf13c917ae1078b2a8bd30ec41d382368bcf2c5c0b585ac8bcb2a74590426984d22c5a2f1c07700de09022f0ca35178228f22aac5551641177e58d8357046e01341c345dd96422b544d48a9c8bb726844d1822a8bb31cac58a45d780a60dfa2b7cab70ade2c822e0c26d04de09cc11b83a30b822caa2eac215042e08a22e9cab3132e2a922e8c4d309b22caa2e7c811102a2c4458a804301c1173643c892a8b972d3c12241c9962a064458a815103da07222e4c26f02a2091a2e3c3a1046e00fc07445718ae209cc12145c582e2097a2e1c2a301c5170626983a506c516fe45488af045516f62418485046d16ee2248447045116de58d838507122d1c4c48b128b6b2c744308965156616ba2d9cb1d12162f3c48645b186ae0d722d7c907163916b613782668147097c13280a30b5709c411b45a790322c441ff85a58122037a2d1cf5314223d522cfc945129208e22cdca49113e28d22cac2411696091202cc0590c162c6a142cda3050a36922c9c7850f062cb22c8c0a1046d163e44e822a8b1b24fc49d82388b1726b44d5822a87070e0c58d45899aae35b213acda304ea36922c1c8531219046608c8b128aa7243c58e453f8df614f635a86aa8a731b4c4fd45319f120a547c545239626046e159811a8a43046c589451f8472216c487411596262d4408a409f813e1954589451b9d2a3aaa28ccf0b05163c3228bca73147d144e7d585128a1b2e1c2ab43118a1a0c4228acb1b0a020e0a252c4a51f69144e2528fb28a2310a4228450f8ab22dbc2a7450b94022c7a277c701147512b656a84ac89db2c6c27c838489cf2c6c280838489c31e4435544519642160422844d18ed61dbc59644c3852a130a262cf53090e3d52261c4d108fe13c428e44b391ba2e7c46d44ad90f2248a252cfaf053e3ec2251c4f9163d12863d587a90455127e44b844e893b25cc494449b8df228fa237c8df11c22cb216cc2d908db21f458f446b962a1ca45dc872688cf2b1c5688b2c88cb21bc469445196420864228427b9b4609ec6d2446182e613ec0f5445990c22acc4ef44539632) (ReplayFast.packedGroup 6 0x283c11c443f887e10e43cbcab50aa11e3e58a81f1008207123c6c56d0ade15423c5c701149628fa219c8570d4910c621884328b4b2c4414d85a48f13088c11082288f0b2c4414d808501bd1e0e221844104511de658a84e502ae1dd60e08b6703851dce0f681f1046d1d9e04883da8ecb0bbc272835a8c431c043104763962a0a6c0a481c28ebf2c84559899f0aa11d7601c819b0cd11d5e58880450802259406f875581222c723a9c9a5134e08aa3a2c9a50e7f21bc349440192d2100458e473d92d2259458884dd00860d720f2c1e103ca1a3239ccb1d12ca16ba399cb190dea20443284731811a1a22303cf570c0d1cbe7968f488db73cb47a143499e3e3bcc1a446d99d923b7236bc3451d711b5674f8eb88da33a7c75946cd9cf23a32364c2c51cc51b167268e628c2f393473446138c2e184a361cda91b7d1b066d48dc48d7b16846c946af9afa364a355cd7d1b3116762ce8d6c862f0c5c6a4463d9a623522317c3171a8518b66988d428c23184431686db1e4118463088f2e8c5b18b41a486d91de918b630a86d71dbd185630786d51d95183e1a286d11d690d161a286cd1d410d1619186c91d1d0c8e184862d1cf50c2616286151cc90b16162830906460d1470a42c5858a393a184c60d06121b146eb460d8c161b0c6e0460b8c061b046d546038b421af46ca45a18b421abc6bf45a18b3a1aac6b7459d864e180c6ac4327862e0c9c6a242bb849e004c1bb82ba862f0c7c18b8d328067003c006824d00a610d401944118356104229fc777040a18ba270c7071336094c36986b709c10c3e12989a70f5214fa161caf10c79057e161815e85eb168418742e98b3a0bd215ec2bd197a0ba43078cd4863f0af418f860b197d14c6298860c8dc31b8430646e58a621b92396c6e10dc91cae7a88f648e533d3c7b247279ea23d8a392cf4f1ec51c8e7938f3a8e433c9c79c471f9dd217fa38ecec11dad1c6e75f8ed68e333b0476a47179d7e3b52388ce951d591c267378e848e0b39c474247039ce23a1a37ec3471cb10afe6e582be8def373415f46f19b3e36d2377cda11b6d1bb66ba8d888dd735dc6c5400b80163592374c00b1ac50af637482bd19311ba664a8cac862b3ee418a43379f6e0c52192cfb91f790c767db8fbc85930b246a642f38592352a005c2c90016353a165c2f31a690b26374831d066e0c9416582c919f91ba61798d388dcf0bcc69b43159f760c52252cfad094918367ce860c8dcb3e6c30646479f32191a371cf970c8d14c67b985308dc33dc429846199ede186236fcf6d0c31181e7b586068dbb3da430346118db63c722ffcefb0bfd0d3e77c834e8a333bdc28c86111e09146628c8f128db71b6436d8ef10c223c0236dc5191e1d1b6676d86d79d8e1b5675886d19d3a1b3674586c99cee18b67308615858a392a1a3ce1b068d0cae70c832a8653385c19446139c260c8a162c3450c26185470882c51c45185630a8e308c27184c71f42bf9bbe0afa190cddb06410c666ec83188c2f375418443458d8a0d1430b8dd30c5a379a30bc6171be91b166de86c39b4e1b066c886bd9af61abe6b586ab9aaa180e6a08327862e34ba18fccd305d10c5e3078603064e0c7c67a8cd1062d180e3018d208c1f32ec305cc9519510b5661482d486a3309c16a431586a20c543058fc6862b0c547e7435186a2183c3058fc48c1f0c547e645318a623e1c3078f7c8a6314c47c846198c323e143078f7a8c3314c47c746078c0e3e0c3078f788c0f14c47c645ff8bfe184478445ff8a323c5a1a7c34f0c223c1a1a7c5191e290d261a486111e050d2628c8f10868f0d1c1a482c51c550d2630a8e38868f184c723432b86560d1c1628e28868f185471b432b8c263912194c32906560b14713432b8c2a38d2194c6131c850c8e1918329058a3892194c6151c650c8e3098e40857f0afc191862d1bdd0c8e30b8dfc86430d3c190862d1bd90c8630b8dfa86330d2418c862d1bd50c6630b8df886130d1c184862d1bd10c2630b8df685e70bcc19582cb19f20c8a179c6031a490ba6174832906420c6467b42e98c06348a16ac3090bfe181c17982d505d21862354c045162110fe21f899d163d1a9e4d386b70f32198a206ceef1dda103477684011ddd10364b48b1c83572624589840d130a2c6a0d4c1a9035602b42d840a381462c5a0a0c253033205b40a046a58002229c438884c880f0ffc58e840712151a8e58e89410bf501fe127808500fd1a8658c86768d3f17e451d8509163510b6129842d0296050234ec24f0182027403f469b962a292c360872e8ba719dc58c45cb84de05442e585c88a7b094c29e45ad8ba62c82215cb1702ce16b216fc00105ce10ac16f400980122c0a34ccad5163e2b6c2118b16859f0b3c58a469796422ad44d28a9e8757094c1d543f787ee2c820e3cbab12b9071658a81c516b6071a08ac115023112ce2598b1a817f095c05f45578aae2c822a7c54f164115662ac8b2088e311c458f4007800e210a34ac73116290f6e1ed8b1c8d270004426469193fa2c7a347c00511251a364fd8b1e8d17280c58f45a991a62c6a153c2a70b511a260718b108d0f243458e468592122c72171c09f05c51a0e00082de8d03242c58e467591ba2c6a338c8d7163519b6129814087b30f6458e43dd87ba2c721efc3df16390f861f08b1c884b))) (q (ReplayFast.packedGroup 6 0x8ac58e893715662c743a988570aa6253c493869283c3094c58c85970b3214a42a085330a8e151446e887709fa12ec33f86770cfa19ec5888b1304560ffc48387531276229c0f08951163613cc27c8b1f15aa24ac0f283ef02ea231449083849277249c34949218cda2482496c8750d25249e3a2887509462c6a490c22d1221247e55a8aa690ef237429485410a66151443b491b8cfe1f7c4824917934a1e72481c8751205244658b826716a2098a487c057162524360a4890b853608fa484c3ff0f7521de58c867d04a619ec1158b110ea621dc1ff890711621a4a483c2f110ae0f6a3cec89d0f3921de43a8877163e187c2384905962200fc1ff80e4920721dc23848d587fe2352405ca6b1142202a480c2a3047d23f6022846a8b9b25cc2e648fb90ea21dc23d48f7807e08da479c22b081e21d4478c89d0d25239e33f87df01cd239637a865c91bf2b5446f48e3932e238656a8aa68fbf19dc3ef8b1091bf2c7c4478b1691bb0244588467982ca0654336415382a6121422e40c5818a19e458948db95aa2a9a46cce5d163639f473f86291c921b1246bcb210f9616e2106c0df00d60382102cd511aa60814106823691ab0bbc26a835a814f070c053866691a708fc0548242919b0bac1b148c58242048c59548c3828a0594336487b962a1afc5258658860f21ec1838b1a863f0af418f8125196d23061688266906b0d645c083608fe715b41ed46e1822a210c317c40103562572308c7530f390dee58d8a6511c20dea2cec63b1a7e2c443f98ca70c5e1624414859c86a30d44370440d881a20d431d82d50fa618447a1471f881a1c7a1a4c835081a0d22303c3510c0d1b761a886dc917f18ec41a840d05aa1f4c3088f488a33103428c46e78c761b9a309c7d30c250b1631d87d305aa0b1473443298fa60ca2305c63b05aa182c6e2432b8fa60caa37ec7d30df90bce31d82f2859718ec165431785aa18ec18b42c98c760b221a2c2d50fa618ec1a28eb2861318ec3e982d506111b2616a863b0fa61b2235ec63b05aa1af2301c63b05aa180a307c2d50fa618ec307432385aa18ec3e983231d1922f616a863b0c5d183631d82d50c1922de16a863b0c1636fa457c63b05aa1672193c63b05aa0c9a18fc63b05aa0c7a15ec63b05aa0af22d0c63b05aa16846cc46ed80161bb2375c00b0dd51b5e31d87d305aa1b5a396c3510e5914c61a885308dcb0d44372461986a2186236fc3510dbd1c8e41a87228e4320d4390434f881a0d3a2ffc40d1dd617fa44dc8351e45224e41a8f2491232c4408f803d01cd223e0b8866c911b2c7c445c17304cd222613a8db0910f039459f8688910b1a145e6868091072c5434a8baf0bb11de658a804305361de2440c0390f4d21fe1688b1704320e6a43ecda305263692439c307125521ae1c9803f06c11a7e34f8a3b10c729ac58f485d963a02442ba83d890b73d7c7b085a31e7e3d1a42ccf5310423d52427c2d50c760c9c3268588909b21241ae484b8536037a424c38f07222caa423cb1b04e209bc2ef835706020e22422c091012616ba421cb1101c22d2c0724841811609c412345a59622010c1ff85a48fc715d43f1483f963618e4740483d8c7239f241dc4a50dc6144c41948399422125c58f483181222c42374cab310ae277a005c63b0dd220e469f88371062002a41cc2f3001520de0fa8d2a906b3c642228f1a8c7733c40758cf286a318ec58d8a731f010b5616a86a906a120ce7df831490630b2c164482b89f2133a414c64d1a59209e27c8470904b055c0e14049809200d433448219436286411c4125999e0494666430b962a1db437c830a903f014c40a481d933e2a9a40cca730b51205601b86689017293c24d4809962a296435f846a900f0c0c3414805807619a2401c55d0ab5200605782368d732c543b486b9059e2e6c34a400995a200220ffc769047106d649181ff125606d411c47ff909e1a4a1d8c3b106b11f8e04887e28ff73d1c7ad42bd994e0af23f9c351008a0b523f7ce7d0fdb394473347819aa21e046a941f59aa207d46a947eb963e03ec5be84788fd33cc47a347e781160a2432047e5863a0cda3f1c157047d1f862b5855a8fbf047c589459f9d86167c762400994de00223eeca4f146906fe2a981bf0b5d19c604d80be86f72c6c3388bd106f51f2e56a8587163d120624087ca8fb724ac0da89228fb321844f446ad87420382098c6ad0cc504ae6678ccd025604c411b47d78cc608aa3eacebb1da10206040866a8fa738341788e0e860b0c1434141ff963621ac49581ff0ce91f4643586748f9f19640d8865c86170c2c5d685d88f9b067c11b47cb88fe2caa3e4cd811b2d1f1e58d860114e619c23e2c63512211f0e1df823910d624aa0ebc9df03ae279a28fcb1d03d20efc31a851e8f8315b424744d789ae0be23dfcb1d10c22b142d7413382662caa178c86305e22c723dec8590d491eee26e804306b51ee61318b6104c91ede58a86330ee6199a3dacb1509ba055c3da819703851ed658a84dd02ae0b9c3d781c28e171c2c383822a8f5f065411446ff8dfe1bec115444593722c8422289af163d1eb63868a7314651e9e1ae8b7b06c11e9658e8631158a1e823d1c6fb0a791e8658e88610e7107ee4f281fb13bd1e7e4cc899b04551e7642a869288672664219479b845217540a04799941a) (q (ReplayFast.packedGroup 6 0x2a2e6a88d5316d634fa544c7530fad02d611f80b504812a1e10a843d111d2a16048829b047e2a0e5b6823c95032594200894b02120f6a53fc2ff0d0529f658a881110f5108e58f8581084529ee450899514d6292451f47c196420ddc3e0481f832e207a15dcb1107fe010c28141f383c20aea0f7c1f303de2caa53bc99f09422a9a05fc2370b56023c032c06b1372019405f4a759ab619340fa4a6f9d763d2c536ced1142a051a0facd2d0c7a2c546ad8d5d03ea34fc3164a67963a25a43404a6590a61a4a531c9c114bf18dc7664609962a1da435d865c80b3182402c8b1294b7024411f484d9b460a3c6d246ef8dde366c6c74847956a277a339c8b3146908964ef822513c519be337867305691c8e2e8884c8e4325cc423471f8e3e1c8a2ffc5ff0e450ca62ff872086330c6419442f385e6357a449c2c91ac11c8e44987228a33224c79b43478a323b24771432b86561f4c1a38e5a93370cac72b489b8656395228cc51911350d3e773834e837b1aa40de45098a1229ac58f45878b0e2c5a284c50915022c6a151c2a3162121a6434899a932705f44c940ed82f205bc45980ec8ce300843384a579622047c0f080e48c2305f43084a0582fa281252acb1d0aea1d9a46bc58111ad260659087950d2d19e60a18678911b2c5c56a87cb1119207e061881e92871c3458c47bd93321ef23aec3350eb9189e58f85810c4d0aee00682ba900f0ce440344418882250a46dcf531eaa17bc46d4885910a2c72004c981001129163c886b30df6198a16ec09305b90b5e17882d68c7b1b9c31e47318e622c4208bcb130136045a51cc253045128c645988b1045528be56a864494572ae42dc4a278876288621e8228943f1e542a84a1b83fe220a50ccb210b76123a50bcab31641201e21d8806942b3b941a74421964226dc2104a1389d20a9a506cb1100720392505c99f15661912503c6b70cc528160bc88751325280e3b687608caf2b0c32b4a018d8e04c2062c0c5162127fe38f872093fb168c58f49fb864e22bc2c481f51a7d27de26e88490ea926ae4d58637163927b65898117168e1482032c06500ce090a4e5cb1101160e124e4c99514d21e2a419cf290e5e3d8437284a51066144c37186191eb63d742d18f3f0db5271e76689c191363b8428c49bf81362c5a3dcc02100322c5c2d5809b0f7126f650a8f5493771ee458b49b980de01dc12149b1819208a2035c06b00e6090a0ffc76d03fd07660ec8238935f008400f80190b5619c24d5cec307e23b12095c021003e04ac588485b9e523cc47a6872b0e5a129441985130dc6216c36f499d957e195a4cdc79f10a21a4a4c9c5db10ae1a4a451ce73170a39d236cc6d90691163e451858e932319f433d858a8fa32c6c4b987d0931f1c544d68a32931b2c7c242816b0fd5221e4438b1081db29ac0768a3293171afc52589de9313043411b4987847e01b4122483f9b2e36b218fcb11194e0c7a2fec5fd107d0a1615a88b10d2509ee142827b165519c61d086708b5709bc2d54979909225e24becb1100860a6c06e494584e22c5a081c471020611e24a1c3b305ca0cb4403494180720d6a470cb19045619ea18dc12102460c6c1d048df95aa16b246dc493165511b633b8b18860f0c1c236475586be2de41ae4643881e2382311cb1112ca1d522e0c4d503c9150626a85c0805f00bc02a80dc8947081c1058b2a83c303040618228816f0ff4595407d933e15142a385330a8214a458c81e1162225f403e80eb00f2250412986770cfa19ec4a18b13045624444a280a916360d5c25180b70d2628944ef45b18802116e3198643046d051e4498f34816f0cbc22d84d50c46051a03ec97d0a8a14a40f08b111282094c58c85970b3214cc2a385410cee19f433d894316261d4c115894500fa1e542ca80b710ea22c434940b7962e2c6c1978b1f09f205c405b85b080fb2c6c1978aa711b62c7c27c88df00fa16c448880b7816e1faa4c2c40103c9260e58a8195120d25fe4098a550cad25f658c867b04a619f4115889d0a8a14cc2a0852903c2250c2a389a5128a1a4c58d84a310ea01e403e8b1f111e2c5a4bdc0910b6925e626985d1118a0ff4204842492832acc4a0497196f20f7a4afc1710fd5256e58f84fb08e1256658f84fb08f1255e24a8a11163d255633e867b04551ce6049873892a704445aa8112929710044b283de92932c6433e494781d6277205bcb1b021602c409e8357074208dc2ef804d007e102405b80708b632c5c0b8888f12221fac23884af0162040c1ab85b1046d128e481887509452516453886f0d25250e33e82530cf608ac58882f110ae2c741f08b4d07b924863ca892092832c741ff809107bd145602b8514908f06ac4bb8847162524ee0268114924f2acc4cb8456924304cc58b409381262c42483cb1509ba070a46ec821000608da2e0c7a7007e170243bc79515722a9a2d8c03f06bd115e4f08baf13cd051e22b845b028e0d5c1b141c38086070a0f2c32f0b6107860f08b1d163219f4129867b045607942078857126e21d443b4133828a09bc2ca40b7816e04ca0f2c1e503c215042998b1f163219f4129867b04561d4c46e8171162d237658e8857126e240c43bc3ef129e1a4a33fc03f108507960f081e51631160e58e89650b0513f6025823687df2c7442b8ab30aa5079633e82530cf6) (ReplayFast.packedGroup 6 0x24b22d6cb1f0b5a2c825cfcb110c4a0e1408783a0973b254c5894a1f96422ae450f4893914228fa149cda30526369220dc6d30835183e30786370db11b8e79e8f3311263d1c3714865813608da206c40d0a26181c32347ff90ca1ffa5cccb150df2292c3044b9793522e545598af3116629da371cf610dc52e564ca878a972713845184b859a7e2e123f7ce5f1636392431c87ee8b7f16fc39f4b85917a2e1239fc85713421cfa5c8c8570e7d2e364a182469713292444c8a3e970b16244148614907b397c58d8e531cce20f20b1c163167d21c63d487ab0b7e128443889928eef1ddc3be823896e305245434b3990ae1d1259ac7cb0b021912147cda3051e369257dc1490cd92b9601a8b7093f71b2436647e591d208e2371c6190dca1b8c25285130fc9224e58f8f3d1e8e2b92419c6e30a251f4e27f88488c772c842ae85790aad0c7e57d831e8c2b2cd457d89fa86932ce441942d59d122bec59a889306921f4c16a863b0c2a3b7242dcb3910b5167657d8b350b39213e59a8afb109d10367448afb166a224c20648bf9d122cd457d8893117d1b3674486cc858b2cd457d88930589182e57d8b350c151c4674487108a373a2428d431795f60c5a1a2ce8915f62cd444983448d932bec59a86c88d7b2bec59a86bc8c072bec59a86028c1f3a2459a8afb1126183a45ecafb1179183657d8b350c1922de57d8b35116d22be57d8b35115d0c9e57d8326857b2bec15e4589966a16222d0cb3515f61682376cb350dd9002e59a800b1aea362a36bce89166a2bec44986d6894b2ce425245139672144a5c1ce891d212e0659a8d7296ff2cd46b84b779d123a4a5bac56f0ad615422d6cad50b592dce0ab856b08b92dc602386688ab32c842ac8b71091d0c8e1b981148297052c3364309966a3a2457d83090d9a2cec191483b96721b9441d4b6b84ea36325b3c0ad04892d8e41c825710412d86178862492af2d744ab4b5f94961c0451a41c389d6292c0e18b1496bb2acc0488b1c96b320e423946c18d820c625abc10b07b12d562758a3496a72c8455a8a1e96a32dfc1ac4b4f9492267c51a4b4d824e2d260588236931301d402a8988968b218457a416582ca2cfe0a1866c967b28ac5904b3b9cba228c72f4b3996722c7c7d38ae31f512ce67d385871f511bae59a8d730dd52cde6ce862a93f305d42c389f90fd5145628a8b1a85270a0c58b428f85260a3c11b4b359ace086c6b44889962e363c6cd88888437086c58b4b3380820e4c3aa4b3180820792597c1471e9522b645388ad04552ca61e5855292830ffc4a0464b8e1a192a591c3ff16451ebe0cb87ae964f1b0c30945c1846e00fc2e04b2585de0d8a591c03f06c92c3e36886d8961b35e413a8d81107d2c2e0ab829b10812c2614d8b14960f2bec5898cb9024a0c9a582c69304552c0e58d8501065e0dfa580c14f02812bfe2d5826895fb0c7c57dcc91018922966c18d9713b9227e44d8e6a8cb7231408a42dd913e229411542c385ba0b0c32d4af98f221e4c115428986ae0a244244af782aa090257acb1d12ca154a579c8b10f151a2e38a86628a17142c5e9868a95e303ac0ab89de8bd339cc2f48e7487c30c646d68dc280e701cc11b40e79622210c0738401108901be1ed806f07c110b60b8842c8633224c18c46139126184a190c89306411bde44986f6857f224c15f430991260c22364c8930d910c8e44983228d5b2c4405386ac95df2c7455c85ae8acb15bc32244318862135426742a78aca0a9a2fece6d0bf9107e20f8b209407268c50349578ade2ad411f483992ae20e411b46018c02280a576c4df09aa17b247ac8f517ba2ba23c3cd510f0e354a575ce7311d639d24eec2751b59237641c88dc83b31f3c0ec865c836724d40d9892891f3159c15348f591f223d44ee4605915a18142d44ae991f223d44ef4691963e1a345ee869095cf259444b895c95cb168c7ad4ae19566238a56fc7a912a92b6e34a8ad99736197256bc80f102e2cb2569c94305552b3e20089650f752b363b5876f07e50016002823891bb255c46e406b80d6272a052cb1f104e13e4052847a9597036406d835a9593128447149af811626ba413c827163d2b0e58f8175104d2afe03982648a7b269c29e4ab196360d5c2734aab963e05cc4ad494384e609b459540d181a2000406580bd07662c7458c88ab1622113c4b2840112aa26dc53987ad0f761e2c58a40d181a22b544d483b3163a000458c89550f522acc553463f813627b2068cac3162203142a6853b163e2adc55580d101922c5c58d80bd019600044a18b19133e2b244aa87a90c7e0d5c04d8271157e2a7a31fcb1f16362ab422f8ab10c7e13ac5a08362959303440648b1f017a032c23d87eb09f205ac34f84eb14962c5414d804306be2a7c1ab4ac396261a8255fc87f157b0a8c3284ab7962e09bc0b58910956313e434f4aad96360e245a3819c95570ecc58e8001114225944ae8b190cfa2c745598a7710c224542a94aa3901a208c3284a439486298451f463f963e2c5c07d8471122213e434f80b1027a13ac1af835b071e0d5c20282790c7d2a8658d850700ae0dfa54fcb11023a272a05bc405016d2a7633d8158951b2a3458f4a939156113a547c509095228ea546c507084513ae2758a4b1629224e6e882a31b9d0b2644982c91516351a164c2c91abd)))) (q (q (ReplayFast.packedGroup 6 0x1cac3e341f3802600540f9499382f2264a434c89d14c90a160bc817d05091bde0bc817d10d10cae37b832a857f0afc19546fd8dee1bf2252c2bf0df90c962528324863b129418e471196ee1c425a6cb771d512a3e5bb8ea685e70bcc5c042c985922e02190cdc9064128066ae8b7e92f313644bc40e38546038a260c4c11629263e5d58b20921f25cc58d81ab12ee243c1c146058c0a2c6a490c179132519c600f86708c2305e430848a584362482019c0c300651bce3798a008d7b13ac54741bd81d606f233cc43d0cf1056e075815a85bb229458b41f580ee2d320f8c509163e2c640fa82dc809700f408f81f1009601c2309c6bd0c2524ee4e086d51d990b7645089910cfa19ec4c782dc86eb2c4c4628375165522de589811f127521c604e82288fdf15b454247e5843e021411f47d1810a1a72375c2fd0ee51a7e7688eaf1d75168617e868287630e8416341f583ea265458f404180820ec2041c0970105142e45b861286e705440e0431f915628ca0facb151622010c0fa81dd03ce2c643868509038a13ac51d431990e22b82033c25f00ce099a13fc7e50d1d07d65888b19163e26440628b15163e1c345f680431a7e392431b8d2d05960b245c086eb0a123d9c5d18a330d3e0ffc45a88ab03463b6474c835f1636397c33b88b1071a0dbc1b98639162632e4653831f12aa04945c281f50da62dfc2858d871b061bbc59b86f70dfa1c2428d8db91b8e0c8444d8e6b1d022ddc7538719162e09fc08a811d040a16846d68dc306321fbc5c18ea31d7a3b4450a85ff163e2fcc7ca87d097ef36b436048a59b1e22921d1c3a30b552fd67578eb68d1f0efc3cc868f04712fce2508ae08c17182c18c4bf1949221844ef4ba38a1228cc5f688b506b5172e2e5856d017d0b7616e8ba3045527162c486aa8d8725a41ff85b28d7b1af413a86c28fa33cf458f85a3138a1c9479487d097df2594450895c97db13ac4ca8a8e90db22c4502468f90da217c3474beb83ea2dfa5f4ce7f17052f9e2e7865097c70b443284bdf888a10a450f4bdb8cf628c25ecce51179d13a61ab862486cf010c20284e906cd25be4b0896f12b92f5e524899514752e965d2861293bb0acc088428393ba2c5a13fcda31b4a0a0c13f835697ab22ac51b4bd3915628da5e8c5191e952e9636e86c295d7392458d8e5f0c722e9246cce731cea2bac3f248a39706228c46c4bcf9cce2f025e6cb1704ea36b25e5ca49114219ec33e85db14790c4e4628842855b2c5c15683129793371c1904bc79ea620e47aa4b73885216f45b94bc59ab62dfa1b3c36706b528de51b8bdf14652f0e275899f14752f0673e8b82977b022c1ab436786ce0d625dcc02f046d0e8e1d18942976f18b42c44bb5843a087c1144bb1835625725d6c3fd0b392d6e1208b5b04852e4e2c48d82968727544e885ae8dbb162435746478dba144e323851295e7394c7334acb9cfa2e0c751483d907a2e0a53acd511aa6081412b877692a73adc4e348f99b860c62475c5891b06365a041c0830cd509262d5824891d301041c9835e8fa3051c7a58f5f0f8f1b7c41d460d89d628ea14ec29d11f116b63f78b828b3b0d8c5a18360897f1834309427b84f613e458d8b11097e16742d68b148d9b3d4c5b18f548cb72c6c47587c68b5b2b3c5d944a989522c6a2cec50904f613e458d8b1911561e2c4d089a312a913063b486bb0cc112a647487d084f72c4425f827b0a022c6c4558b19163e14245d98acf172a2c52028c05101861d721bac2b1058d00ce01c803284f72c643868b1f14f62c5c2d68219162212a425f862516320dd45678bb316360dcc1c6863906de13fc72f89091d321eec20283fd008604b47248ed91762049431b8eaf063e1b9c16486eb170234fc6a38a7516fe361c3778f3d163e329c25e850904f636e415f86fd0e12146c38b8af3175a3e5426082d1105a254c6c788891972026c6e3859d0cf6081419088a51136370c73583191d021fbc5bb8b831d4e3a8c75d8eb71da23b3450a89c10bfe14647a5872b0dc61b6436886cd0d8a184c36186bd1a5a2e4c5ca44c1895212fc3128bb316360dcc1c6836f0982031433b867d1322045432d8aca95e72c4425484bf0c4a2c641ba8acf17662c6c3dd8bb115e52b2e1d08acb014d2bce588829b018a19dc54f8af2976725cc455895c95e70a6c1b7837306ae045406b85c886eb2c5c1ba82190b59196e284873315e62be21bacb17097a12a458885ad172e2c6458a8375163e2eb425f8625025a2ec425b8bab08da03145d98b1b09fe0dbc1b9865a972f0a8420288f886eb2c5c75786371c920c7c37382c90dd62e0469f8d4714ea2dfc6c386ef1a5618b458a864d0b12360c59b86f70dfa35e435582751b5a3724190889b16222ec46dc8dc30632394473687030bfa2ddc3888717095212fc3128ed9024a2c642d68ca7018a19dc65c86030d86184c30b8bb316361fbc1b7838d06e62e0c08a8ea907423aec7688a150bfe0dd474c856d01220ffc46980d906b50dd658884a9097e1894724863716322c7c25e85090c720dd473e8e5f17061b1475186cd1d6e1b4476686d9068e3ccc28c8f4d0e561b8c7ca8ad5172d2ece58f850911562e525d8cb19162619da5d7c86114922b144ef46c98d9218e43664bad93522b5443b4bab8af22e9e2b08556974b1b143664ba390a6) (q (ReplayFast.packedGroup 6 0x2eae4b289f5914225724f7cb1109b219dc589840b00920f2405e8107067e0d0c16b82e907720edc10f806300c20c4c42183a101ee0a3420e436f88720dba4ddcb13162e26ec291811f0b550cde58b82b31115012619b84c9009126f60fc851c929b1b2c41b8bc48bb315844678436876319ec4aa8a310d25012619b8b8f0cee2c4c2a585011622014458b82190fa201241d88b170432005c6148c1c87631e6c1148253028a2c4c1598057018a25541d88433129901265888b13162e08643e88b8f0a02307c0248b13162e0acc5888051018a19ec31f85d9017208a41298a31171925361be8a8c90032c4c1b48bab06ad1cfe2808b13183e2c5c15982191622165c2cc805716060674204834307220e4c4a1873f01fa028c20e857906ae212404582970a051cfe5898b1705662c4431f85d9962e0acc10c85970b32015c280819d15620cfc1898579085507de14381f7109105a62bb8169092211f2212c1230849089e504880f0fea1fdc3d189f513de24ac32a850e80932c5c1598219163e2a34445883f0b0202e404d82270282078458f80570a02189c60e81730336012440081ea866f19dc5898337162201442dd821f0fa22c5a2c9c5930bb10cde1978336868326f47a943378a960b041f3850114962c4433b8b1300ae0bc4062867d0cf60144617833708022534467873f1622014426c83e700ae14042ed834105e20c1c618825316090d065568b0302ba0c4a19bc67b0cfa292c178895d0356243c4b9837f06820c1c05c84cf1242176c0cc895504521ad410f833713bd233e2bc8b168e7f19ec33e85db0f16253439f88cf12aa24ac35a88ef13bd30c618380b9124608a404f821f00fd0c4e588834307220c4a1aacb1106aa134c1894c2f8a96292c1788a2d14621ad44ef856f0ab22c5a5ecc67d0cf62f62186c2d905ae0ba41864c2d81e6041c0ce406581160192615c29703ed30a645589c89807300c4564c27860e21e40ce4c2587a60f242474b97860e2ac2445cb170b0205cc12f483f962e1604445475d9b0220fc47c42f989ba0be226cc4d9172d1b2e31e864d178907de0fb82cc8a971b2c063867716222c5c58980570a9611242a481e10fa21d742dd40dd85460372564c40f1259249e4b2858f17610ec65898bdd07611b2e36580c50cfa19ec1978b110cee2c4c02b82f10a022c5c159863f124e0d5c4878c231566309458982f1081e2b5456484190d4a027c60f8c12984b1d4c3138a8d08ae042c183883911ba0e8401f81b3126a1b0c4214c2396260acc02b875d065e14041768431074202744f64bdd81e6041c1c5463f9626047431f4927962e086402882f104de10ac446841d0b02149404e8b1f0862249c5ee8ab310ee0aac52589de890b2c7c0b484850fd530861378c188d972c4433e85470a66151433b8b13162e1ee43e8807d00a23074114800117e504c63658130983f03cc0838aac983b2a343e880b90451017658881e1045201fc02e88d307420e12218c2e70862306e0cc8228983305542ca4c17852e091a5f2c5b917ca154208bcb13023a045a5d4cba90ca108ce6d68320844f089c1198436982b072c4ef415982b22f4a4dcc9b9046d2c1e5888ca7160d2f3e74087108c5318a47244907962a0a6c48348259636397c31c8bce864b0a6c4124315864a0c52609c3a10a413046321867a981f086c3ca854e885b08842164c0d9b1e182a605cecd069d30264cd8e6a980f00f40e24c0587fa250a34ec2230d390a9e15282a68f8b24d43e24c03849e16ea3ebc70b0fad2f562b38bd497b31e7c3ce822a96e306545b8427b80a619a20f8c27b03e12f2e33e8ac8972319f433d8753172208aa5d3c22107ed2e8e0538236971b19f433d89550f3e2e0e42b892c96fb031433b8a9f16250cde2b78ab3091d0c7618e8336961b21145c6498793422e4242dc2bd0c591bf67408a8e89eb3abc368436797b23a8a191c1750d4d07c628481f117962c620f8cb19162a2c4428481f1064619ec5d3432396360d9c2828b7d09ea1bf44cf870d0d7a28dc58b8677116a22cc4588b130c4a2fcc1c68c010646031237ecd2d05960b240058afd0c7a07c42838d3f0c5a28046c386ef163214243868bd31cbe28dc45a863909ea141458a8b1106ce3b6472486371ece2c5c6c788890dfa1c246dc8bc9113639ac740871110b619dc5898ba290b714141b384f51706086414d8e5f0c723924586898711f239447338bc1169a216c5ff8e9890b73ca438c89ff1f2a3a8c75e8ed1142a051c42d89c11d9a3abc75b4c01962e160446283a1092205ac13e80fb0a9624425ffc56d0122090a5eac56111892e9e2df8bd486df15dc5d3432386de0c8a5fecf290db5298e36a8a6297f313845fc4bfb95ca08a2573c97315cd01c60268070979b35e46c086ab17992fe6219895497db3af476842099aa208246a94a6d9d7a29b25d6cd790c062c9c5b5850a95eb088c1dd468792ca2bd45d086869757026c5ce4ba3946e22cc4588af9116a2c5c2c08b1104322e0c4888175140625525c1c3a3175a250a5c0c93512510ea6157820184020b321d1c94307520e8a144c17112210a1e144828710912dfe0108b778136028a2dfc7150b7e05621ddcb1705660eea4c3c4e511d2261a5b9cf5311ba3d524c3c1570ad6261c5b94a659aa21ddc6a947c78a32216c7a584c51ebe) (ReplayFast.packedGroup 6 0x1ad45f981d90b322e3c2cb88cf013e027441f822911da25745d88973121e2c0c1638391071e032409085d91655076633b8b1307762e3435a86fb0cf619f43cf8b170566031431f805100ae1364467809f013a20fc2dd8935126224cc4978a4b05f217b450481d9102e203c56b83f315ba089a20bc39107260e341ab85ab085615e42bf8849118a30aa089cb13162e0acc02b883f082e047404d81ab022523b647688ef1496277a467c0c516262c5c159821900ae01245ce8523035618bc204840b024225744b28593119e21ce1398264907f2c5c10c850110e504de1c68393026d0eee33b8b1307751e6e5da87c087772c7c21c80510a022c5c10c8423056605cc1dd8301060620fc3cd85ab045a08c401f88e6937b15b404883ff06ee0f8a4ddcadd15ad25365908ab305ea14042308307122e2552230cb17163e2c845558699166a16e43d58752870f2c5c159821900ae140458f842306060c040b983bb107e04642d581eb08c207f41c38409128524960c889018ee607aa46fc81f045121ce20b81ab121e25cc5818357060e24941f3842a8d77204435f865c850f1aec50785ec826f04dc143483b957624cc5a247fb8afe102c244473f93322e0a354c627162d0bee15182fa8d1b1db4330463b95ae1a521aac93306a907464908a0503a1179618082368b2721242e883628a9707644f24049865e012220fcb210f2a107a273ca311729130e590879509332ae45f240658b56019411b445995aa17921dbc21516010ebe52c86b5134e1162024c04916210c4e0858312818f0acc1d7404980920bd406342e984de1262027c04f0705031e58b804916422c7c0b9867716260acc02882e9088a031c261809d1566175459a825e85d3140458b82e90cee2c4c02882b300ae2c7c0b983b705ce175458081e10452027429183a104de09a21dbc50105e2012458b867705d22c84589805115660edc22bcb2115662c4c1598057163e05cc062867d0cf618fc3a984570aa2191459a84a1111a1fac4dd89030e42237404f8b808987031c510449984e21702218ca4b133e277a1dcc493091a2caa1dbcb21043617542dc80b90d310d5649783bf0bea164a189c0f308e50c36590879514550bee541890085ef027408c42f591be2c82174c10b01e60ae216cca0b16410b5e5958943052e090a15ccb1f02e611da148c2d115790a3606d88d284ef0e3c1ae41f984ee21220efc79515c107461838a8c82d320ec30c813b963e3cfc26287fa8233066c60d4049865e031433b8b1300920b9c5888051176a10bc176856b00ae152c0b4804905ce19dc5898b1100a22ed408c852f02761f4458b4169886e05a403089ba82d30b9c5898b1100a22ed4217822916022c5a09dc2e716262c440288bb5085e08a45808b16826f0a44146823682331404024842f16f6133c0cd84310a9615ac10f848f00c2018c2ab82ed0cee2c4c02b8b1109b2046458884d90a0201242178b7b099e152c2b5819b0862087c247855707ce018403182ed0cee2c4c0d5840b02be04dc58984090816015c2bb815b0722130c0e881f9182504de09b8401027615ac2178b1109b2155c18988ce82772c4c58b82b31846150420e4137963e14045bd81ab1626102c267819b0862123c031824f00ae25744c88a29146205a461386d30d1904665ce811905720ac40ef81d102460e840aa813706ea212424c851c826f04dc09d818a82d30cfc189863b162d057e4b289f482b72c4c4628b2b056227b2024c32f00920f2405e86771626015c2a585011622056c5ee82d705ee0ba417a83b902be14bc2a183b700c601844dd415f8a022c4c02b8bdd017a05a458884d91626015c28083b7043e018c030836f173a046415c82b102460e841ba88490ba2057a0b4cb1f05b230a4581415f891626f20adc15f163e056c33b8b1300920f2405e80570a0230a4186833f06d21cfa0afc5010cee2c4c02483c902b62e3c2cb815f0a8614bc76c8cb9057a1b9c164800b162204946538317129a361c3778db900a218e431b8eaf1d3202f479480570a963e5438084b102d22594200873d183a39241ae8d2b01e60df425286a9109e0b5c72f870914fa360c5e682e90a36367431588f907721c5c5e48e5113360edc4ff88250bfa01847518b4d14da30ba0b4cb13017a015c2808bb1176622c460f80c512aa094c11480611375057e2058b11017a041c19f834306d20b5c17483b9076e018c189884302d20e820adc677162601241e480bd00ae14044f78c3113de2c4426c867716263b6420581ab19720af437382c9001604946538317129a361c3778db900a218e431b8eaf00920f2474c80bd1e52015c2a58f950a0210e438082f91a56213c6c18d9d0c562f241958bab1c92226c382851b0e2e27fc0ad8401183a03cc1be82d71cbe0ba473583b91d020edc547821f00c23aec1b78ed1142a051c617806306aa0d720adc677162606ac024895d0a0210e45258701079202f402b854b05e22ecc4588a2d183e139c4aa82d704a61ad417d822913be278c0af821f00be15bc562855707ce21cc49a893103b20a8c48088d302b530c658f8c29061b307c18684e6985f392479486a9007e29f41478d79179a23e472888251d463adc76689c11e623d3439583490db21b445758b270d5e3634159858102e616ac1354c1d833a22ac4e48a8d162d))) (q (q (ReplayFast.packedGroup 6 0x7de610806483b3055c48541d18ea6154207ccb21081e1162069cb1103ee044c21780d30f221e4c58b8a3103a22552069c6771626034c0fb821b022610bc02485010ad62c5c15983b71842076433b8b1715ce140408981f7043615ac6108b130566015c06280f90356057a0ecc4d500a2189426781d9071a0e4c1ab852f16ed03e658982c701f20e8212ac14f0b29056e4b2858f038d04460a7822881a719dc58981f701a62c5c159879102b60444024811309aa18941c68393043603144aa863f000208dc08c816700c209bc13440d595d61b42069c67716260124088811309aa18940fb821b0ad62c5c159841718420d5c31f80d301aa0d6a0adc1110092044c26a81f7043610bc33b82f70f220c142b1825502b50c1617b8b170f221e5426a821b085e10dc247857f0b2e056a12acb170b3215fc60741d996262c5c1598057044e076400f825485ef2c4c02b84d50c4a06640cd821b085e15ac1138b1703b20acc61082558106200434141118222066433b8b1300ae2b9c280825506fe03240f0845105662c5a12ac1ab02bd04464b281f70cee2c4c02b82550f221e4c58b858f0566257406289550356044400082f684ab044c0fb86771626015c10d842f009214042b58ae704aa10bc2b58b13043606ac0628b1705661f4461081190b420dd4182425581f2145458b82b30fa230845ce81190742026c000823715be0e7402d839f086e123c2bf857904aa165c16b8b2b16960b321bac3a1013e27b2041c083045103e607c8514860b1a0c182841312460f9c21b8219162d0dbe1f483e281072ed40f0808285632c4c02b8be3058d03e607c837e83ef1c040fb88110ca2252433d874f1496176c5018a310eb228fa0fbc1f71342268c4aa41f79496044c2b580490cee07dc2cc859706de2acc2a38aa716220ac45898113085e0e1a158c4d50c4a0ac409b82a30ca20b44446436f89ae07dc2cb8599022615ac02482a316220dbc58882a303ee165c2cc86771626044c2b58965114228fc1ba854302be2ec44688b7d085614521b7c4d505620dba26bc6510e9e1e8c4aa88b10eb228fa1c3cae115ce0e1a21ec30711960dfa215c357026e30621bac5970b32044c217850112ca2c4c02b815f1762243c062836f07220e3c2ec837486df086458b42b18c4a04dc2ca864102aa2ef20fbc6771626044c2b5842f0a0207dc1588113085e14041518b1108562acc55383e70ad610bc280836f0ab6034408c87e515c21154354442b89aa133a158c42b09aa133a0fbc113085e140426c86770562044c2178b1300ae15ac02485010ca203141688b11087a123c26b828709aa089c31281f7163e30a4228840b026e16540aa83570c7e2c5a26cc4d5099d10ae5598aa707ce19441b782d10ab6034408c838115c2222c58f436f84322c5a0fbc38f044e15ac217855706de07dc2be842a89af044c217856b091e2c4c06280570a022b9c22881ab02bd1146088837f00c2032408c443d84322c5a158c113085e140426c86771db235e465c82bd0dce0b246c28113085e135c69586cb1b0236743158b13162236e45e48ca7024a213c5e688f913361bb4377832b05463e542b580490336066415881990336044c217880f102e10f410c8b16887b1f0441d8b1708a22c7c0af88a1087a0fca158ce49050e18e426a8e510e0a18942fe871107260e3414782b104322c5a158c7c1082e3abc74c8d8d0c6e1c5c54786af1d762c9c7688617142a2f042ff8ea31d6e3b344e0851903ee2c7c79e85a318521c947a58aeb0561136626a84ce88af030c33442b1961e1b8a0fbc56b085e155c1c7822706de15f44628b2b0fce0ac40fb8356887b297451f4417984213543128393071a01920adcb13162e0acc06289551622000414386250c7e04641c78357013a059c12f857902b50ae64cb8b1e83eb2c842a8864504362232089cb110cee2c4c028811316422acc17a8b1f162e05cc15981f5088a10f421d8b350baa14d411441f582262c845598b1705ea2c7c0b98b110cee2c4c02880490a02105c0fa8b2115662c5c17a801d0cfa115c33d885709b107d60fa8b21075e19f44a641f5907e09b4138827304de16ac1ab8103060218942c282b903ea25e241fcb21162e0acc44682d88df70e8442145358702097a26cc75309a712842a8442b852e2caa20bcb21043617542dc83030d310eee28d87168227044c588428789a60e4431242278b2e13620eccb170566086420b41138cf60764518867716262c5c113809d0226165c5c785990566031431f81d912a2086402880570092094c114828707220e3c1ab8535162e08641ab8369077610aa29ac42b0af20dd2143c4b1050d0eee2978682844f044c2cb85990cee2c4c0ec8951018a2c5c159805700922e74291883f0812048442485d102be1892089c677162607644a880c5162e0acc02b804909b2044c04f8b9d0a4610242058121107e1bea089c677162601441dd81d912a2031458b82b30432015c0248113126e089c2dd809d0fa22e74291853508161f7c09080a304ca0e34139897902be1892113c67b0cfa1e7c4a8870114960be41138a30907f2c5c10c857910e51bee42485d1050f057c3124227850e0efc49789330d6a17b43e78a09102e26ec11341d9962e19dc58982b304320eec02880570a02031433e867b171a18fc3cf817f04a6) (ReplayFast.packedGroup 6 0x211c18385f082972c6c44b82f10e8a2552036c01316362c6403a82f100da127c44b896b12c6052c58d8897105e208c5df8795052a1a9a0a5c74512a901b61688b19177e20b4589806d1622004c58d867d00ea00bc2a285330a8e0c8c0bd835304be052c58f8ad510f229e4207853886a72c440218b19105a2c4c0f08b1b108610045d943239622010c0178b19105a2c4c168806d03c2004c58d8973060a10044218b1900262c6c4168b1305a225cc182840116221e540a584c3163d0a563a581cf06f6119c14a425f80862c5c06b833d0d3a1ebc114845701de0c8c12f414b8086137403a8b190f2a14cc2a385970b322e3c2f384c3012f0e8418d80f30c6612e423d406d962e2c440098b1b12e62c64299854704a601f4182811d01361004132806d110e0312009c02f0a8e2c443508b1300262c7404b8b190f2a130c58f84e9162e05c403f4097818a14cc5c78b190f2a00bc2cc85970a8e2c4403a86a11626004c58e84e90f5e01fc0a584c3163e1fac55a866d01d601f4046811d05e2221c1fd80971039004e5c780750d422c4c5888b19005e1514299854707022c7c27c80130a8e00bc03a8b110d420e0458f8b1305e215141a980c51572020458b816b0d3a024c04385af065e148a1a9c07f02e22c5a009c47908e20c1c06282f10cfa19ec297808100262ae4021856312ca1f14268835305e216f4177873914ad158e02184dd01022ae4274850b1222024c05889850b5d134648b88dd09a114be03f8253050a08aa291c3570e790ee604d825e87032c643ca84c2812f2a5c4f08b17122209e41dc407f8c9e237a03ac075163601fc1c08b1d012e2c421c0c07f080201d458d802f0a8a14a458c8b11012e0f6c037808700fa193c114881f0cee2c4a04bc32f159d020604b808080ff2c645888677162601d458d8523103e00bc03f822904a6255433d867d0f2a135c1c0885714620a1448e895c87032c74484858f0c2224744ae407f963219dc5898b11018a15142a3838100fd148e03a832f1635135e55a8753154d01d626b88b5163201d458e802f0a46094c5c84523962222d458c867716260ef40f085230802113a291cb1100861e1203ac4d7162215142948b1907fe148c046807507c5148e03e83bd010e19dc589869d162d13a61c081f289af2c4427484d71211145658c867b04a622b4227450b870219aa274cb1d16222b3c54944d7962215142948ae707fe02441ed44cf8802113a261cab511c50a5630e8aa685031e54115840f0c861ecc26742138ce209e41408b2a83bf1e54115875301771adc3eb407580ea0314443402f805e2c7405d8091162102ee0178b1d0a8a14a405d82e5163902ee1ed83ff162101ce0628b110536234c4488236805f14a42a384c305e202ec17282e1156600bc4cf84c305ce2c640ef82f105ca2c443ca8ab305c202e400085330a8e2e3c5538ad1158e01cc409880d09b213a44b482951632077c58f85970b321a845898c010b9e0312039cb1716321e54559867d0cee255433d84d116261adc38387d713be03ec328817504260b44411825f0796026c26b402f805e16bc0498b11053601cc58886a116260e841c280c480ab03144258b10805f25a439e8b1106860a6c017808b00e608dc02a80e1018901ce0a8824504de2c5a017cb110536234c5ad897d005e01ca274c5af0aa61ec4574821313c113662878b2889af06fc46e44d18cfa255433d87530d6e278207dc0fb02ea1f5a261cb190986005c00a8545163e201c58d8b11077a2b3c5d944cf8da61f5a261cab300022f2a069c0d3164112165358a3a87bb2c744b883dc88b32c7403b897108b1118658d8973115621e42d4445980ee01b41ee42dd95fa1b9c6a38bc505b9114658a86f50d7110ae5258a348447088c3e844179b1e142a209cb13013a27721dbc08503b10e7e5898cb9024a22f21cecb1509a21bd41c48ad715b10e2658a86f509a218ea1c3c44508522fc2102c2050c9a2c521bacb2115aa194a1b4c2db147d0c961928b14869335e458b8d8f04ea0d12186cb1101220a6c15d430592ba0bde4538954859f329c5888b13197204945d641699e7e3ccc7a383491ec205a2163c15116ce07320ddcf3f0f8e2c7a0dcc9671339043e10c8b16800f06e40dd8006814b2bf43738d47178a18b42c48bcd1af2180c3058b6b0d8100b658f84f9014a11ec1c4837f005a043c032413b8c3204ec5fe8f5c856317d444142698f5e13742674049865e012207cc32f0091034e2c084368093034c07c8049088a287a024c0d301f2130c02441138b7a0c0423d40499622031458f80d3164203e43ca8811022601242808269018a2c7c07c881101a62c840898501162e05cc18687cb0d3212140818959060e0ac40698b2101f219bc50f42b19626015c15983a10c7e045429185bd124a06ac04f800312520efc52786f5059d09a626a87010c4a0e3433b8b13167a161c24283a105620da434c40f98cee2c4c0698b2102260124062867b0cfa2c441348445084e2e2c58f8b17056618fc07c8ad50436128432288750ade21a461084e884d32c4433e867b0cee2c4c0698b210226012426a8b1705660bdc33e867b16420b1c280826885ef18941c9838d0b562acc3a981f4858f103c07c84a110ea21a2134c67d0cf62c84559875303a21184250830710d107465908ab303a1)) (q (ReplayFast.packedGroup 6 0x2b9c17f436f962e0acc299854700fa05b41dc435396320d4c000832303962c742da8013162a0d4c58c8b8f162214cc2a385970b320bfa191c7a912a90bfe5598333000203e458d867d0cf625543a9830f0d6a2a9c0ba8ad5163e25644ad830705fe02e458b87b906462adc15985f7046e01cc24e80030c4a24d44108aec86a7072c58e8b1900262c5407c8b1b162201442a28547067a08a412985151722253a19ec7d1162d072e58c80b50cfa19ec3a9410d839e072c08642fd92e612b2140c091162108b64b98464816b11b45898b190a8e14a40098b15021a03ac35f86b50a8a165c2cc822d048202d458b827100e601f4137827316221a74140800112a908b60488b10837b0a8c418823e821b00b4589846c805b2c440168013162a151429485330a8e2c641ff81bd15222a64274809105fa09040ad807d077a24440ba8a450cee02a40628955000208a44718a0d00722c7c07780f1156e115c163822d095e0f8c086836486472c5c159888c85fb0bf41388b1685fb151c58884e90a8a2c642cb8599171e01f41de8b1704da09bc1398073050200441728683137a03fc2d5891a858f2c4417282eb03c208dc1d0890485030ef458883ff03c208a4506803902460e842e882eb06c906f658883ff0a5200b42a2854716320a542ca8091037a2c6c1408aa715660f6c22c82e500fa2c5c01acb1104de00d2140cb11012215142948b190f561ea44568b1704de09c403e8b91050106f62a38b110a522c6414a8595037a09c458b41bd837a01f458880910a52151458c8b1704de0a045598aa70f561ea44568b90852b1e5448f428196220ffc1ed82e5006906f658b807d162202441ff85290a8a151c58c85970b321a740de83db05ca00d41378241156a1e5455341bd81220cbc1ff8ab310ee2a9c2ca80b50f561ea4137827300e606f43d484bb006608a40008954837b06f420489270ba2233448d8236837b2ab41c1804d00a608dc17e8228806b1a741ef83db0452042411b803514ad056e4df80a996321e5439982d104c900b6299854702b602a40de802d02b60a040628b110122151429483ff07b604241d08a0d00f10a065888091005a151429483dc845b0e8403e82370452011c08a8b1681530264054891082b72c6458986768147006403480a2805b06f414082c706462c643ca8b11012205e414a8b1b162e1ea43d585450a5214cc2a38b8f00f2003c061833b00a608b44b2858f02b6249c429886912ba0454183843d005a12ec06c845686472c4c236422d9622030c04883ff044600e40198a0d045a12bc08e891101320792163cb1905021ea44aa4079962e151429985470fa208a403e807904e2244214acb19058e19f42504281837a0a041638013162a151429485471632165c2cc8b1b0d422c4c14a82a3102220c4469832302fa05fc4b2858f10d22574559891d154d0c8e062832f16220ffc54f83850b8e048c09082eb06de164a14ac17d02fe0a544b2858f10d2257448e8ab3154d0a560098b1516222c6437a86a1018a19441688b1706460ffc31f807d162614cc2a38b8f09d208a401c8033095e079456a809905290c8e5598aa6858f21bc453869311fe113a016cb1316361a7432788f300590a5605587ea8503004c58a8b190cee19ec4aa86ff0cc605d41298b13162206f42a285330a8e0a043e88b16850308a414082a3045a2304328428196220244589822396220ffc01c8502837b004c58a85450a52151c58c8b8f002a000400b822305ca06f4559828100022c643d4895485032a9c06286770cf62c4458986ff0ca20a8c408883115aa0ef41c288d3163e29fc1d041bd96322c443fc87f50379088e17285450a522c441ff8766837b2c640098b150dea0b9400b8001002a194433e867b0fae1cd434a865d037a137c5cd83ff077a0d6a02dc05b0b2101ce137827107460e941d6823680bb2c6c55b802f846e0d5c1808aac8027088c01785450a8e2c4402e80130a52151c03e808b121901760f0805d1622010c45a832f077a2c6c267878480bb01743d787d1162d01762a38b11044600bc2a281e1050201cc588804309ba01742a380130a520a6c163806b046e18cc200822300662a4c58d428184521f4458b405d80262c4414d8223005e151429485470032007403e805d03c2065c19a8ae484472c4c58c867683e7137400c801b1661071e1cb894280e72284009802f0a8a14a42a38b11038e004c58c8b11005e151429485470446004c58c8b1101220a6c33b8b130a8e14a44868bff005e151403b80731502127c58d807f03e6027458b42238122252c33b8b13121a127c58d807f03e6027458b41c7963a16d44b28093038e24345898965093e2c6c58b822300fd097e603823682970a6c52d40978cfa19ec03ac40f0d4a08aa036c08d110d004e0098b1b12e62c64036830500ea2c6c1788955129e1d12036c14b00da2c4458c867d00ea0bc43ca802f0a8a14cc2a385970b322e3c0bd817f0d421c1c58980c50ca20a8c140809708022de458e8aef08ea0bc42008b7915de024c19e82530086142c12f87af045203d422b4097963e1e5438380c51622010c26e8be7012e2ada0a5c06d00262c6c58c867d12e601d417887950a66127c44b896b12c619ec0a5817f0e0e19444068281156a135c3a981df0d6e2b44563846702ea11bc52884b313d2) (ReplayFast.packedGroup 6 0x1e444d6841a8ba70acc2e98b12892310e42f8448b962a204440441bb9d5e18dc75b8ed11d9a28544e085ff03750c6e18d848b09222312149cd531aa2368c6d282930fe214fa319c4dd065e2cca315c8a1169d187635f85628c2b0dd458f461185d60d82291cbbb0cbd00ee58a803b0a46116c333449d893a2c52305c02100462c6c1978357060213e45564607832e0cd440244af895e2c4a301c2190b2908b61168b1a8c0308ac4378b048bfb176c3c545d9933e17622a5c58d00060eb216dcb150322241a0fdcb150d7e292c0fd82db0a9517de3a98b528be31374197882a8bcf103c1ba45d194e617422eccab50aa117462ed8b88839f073c60a45cf89ba010c31945c79e7a27c479f419f833e0f620fdc6bf149607ea2dacb210ad210a406945a58d0a024c06f4593963e1604214898c8a2f22ac28b45918cfa2c622c4c9c109eb13d476745879152261a2bfc95d018a100403640798df201e22b1cb150dfe19620f5c2b300ae07aa20ac581082901b658883a100da08da2a7c29b0fc5043657e810c8a8f213c30a8b148a732c440f08a9e8a67161c5718b1e8a5f299c178835a8a472c5401d80a6830f2c740c08187077e1a1217ec275162d027e04f82fc85e70bcc6a882c9059634b46958b691aa5136626c8b1c86ab0d5458a4415882a2c821b5c36b10010b7645782dc8a2b2c7c58b816b122202c43f542ff915e0bfa201c17d159100b64cc802c837b20440de4287865e0a1a17cc32f05f10a9e20182a68a1b2e9c590450b89ba2f0a274cb451639135e2218221111d134e590850d0a9d13465528b20810f0ed404342df865a0b7a01ac707006902060608080899f20ec58e443d835610f2257cba9163112b610b87d086770cec40f43ad875a3b0a253ca2f1641127e00e80190409078e0ba81e30ec112760218762890b011406f44778ade2ad45ae890c88eb1a1c58e40cf95462c6204ac0cf00560252237c99f16a511963ba8b1488b31af41ae434f869e3b3476786371d361b421d2c3a516390f9e4cb8a2e85730f9c2c082b9154d115e12e858c889f142451d410d970a0432169c1ff05a510563e588d717c2194a208c4d316410fee369876087bb0f7445a82f887bb22ac58d43b98d8e1ac43eb41ed963e11ec5b28476801320bc004418b84de07b40c543ad9d8a26ac3e643ab963a0bbc52a43a585ca0f6a156c2e5100d0a4626e875484d72c5c10c82ac848b08644a1824480ef0a4458f406980ee01a4135427d874209f4462431f94d2264418f43a384361e542e48b16872f292c0218b14870703142d24381933e2d7a1bfcb150dea182213fc27f16350df657f8b16867b1d4c590431195661542043c0870d390b8e26a8b2485bf0c0c16f42c3963e1e0c148c301151906ce38087dc82b72fd476941319492178208acbc50c9a2faa089c70f1631043669f8b151a5619345db40f989e213dc46240cd927224f4596407d963e16044af4079932a1212016c8551259004e58c8013162619da009c5290a8e2c640098795162e2c44016800f002e01f403c85e3135d00b60168b1b0a8e2c640098545162e1f443d48955000208a42658032816b0b8c16185ae81072c6c60f838d0c49004e58c8083002619ea051cb1b09f20c0c1bf4083963219f2009cb1900262c5437a8b110a5214cc2a38083014625140ad40838106103c05a8ae11639020e0418b168147008400f8019162e26bc0328291014502a61a286d905aa025e31b8e9a810701f4588802d0a8a14cc2a387d1163e2adc58d864f09f201741ab8aad0606078411484cb15c901ae58f8113046d011e58b85ab046e165404c8910806b1ea41d5402d806a03e40168a79163219f433d840f00262c5437a80470f5204c4369860112e621e456a83bf1255011e4aa8857012d00d658c867d0cf600b420780b5163900b602380a9008e2c7458883ff00d601f42a28529012200b40418035162d00b658c8b11163a19ec33e85290a8e0aac3a9802c8153004c58a8b19163a19ec33e87530d7e00b2041c013162a2c640008955021a0c3a035cb1d16322c440628013162a1bd42a285290a66151c08e808d0e620f7c151807700d2099405482ab005a0b4454d8650808f2c7c0098b150a66151c4b9804700320084035815b0b562c5a035c257004200640628b1900262c5407c86f50a5214cc2a3806b05462c5c04d85ab122221fc0ba865105a62a643b687690f85011e58f8ae7010625cc0098b1516322c4433b867b018a19f437a85450a66151c2cb8599171e01f419e8b170ea602d40d9822900720e043d4830f0de605d448883830006007408f804715ca0efc08a84bb08e20c1c1be849d019a17dc18882d1082a194420882a307fa2c4458c80c50cee03845898ab707410e0e0ba8b1f0b56040c25384f1180a18ca1c0c8ad172106ce58c867b0cfa1d4c58b800112aa128418786f302ea24441c08ab316220314001803f023e0efc42184010d86154c178885f0d0608e418381b2870316ac1bdc2e114fd0cf658887d1162d020e45a8333066a2c645888545067a020c1298b90867b2c442a2854700fa0cf41de436f96321e5439943538db6181a191cb11007e047c07042ff85ba23e20e5c2a3173d03e658c83530126072c58e8b8f00262c5407c8b1b162201442a285330a8e165c2cc8b170d3a0dbc11480010646))))) (q (q (q (ReplayFast.packedGroup 6 0x2adc0dd85811f2523b62158b1491bf244c4c944778ffa18aa04acb1f163628d42758a330a12020c21a817108562c5424e8477012a2cd4081411b9626027402b83a10182046a41dc38d107515061fe84a286bf21241af407380e61502468c9f316b118f631e8bc514022a2c31641af92e606ba3d3c357007e1e9a467c275117123365e288370579232e36e88370d5d209e21d8303104d230658f84f903d91f6652c87d881db03b43bf48bb962e1e2419b45c5844217122f9cb1514b217ca402c3770c391aee35d8b148c9f0af44148bc48baf2c6c32785d70451099615782790136099230ec581043220122f9c5f30c3922e66c686dc915f13ec49248a9962e363c13a8d97046520664558818857b0af45e28a011516216a451c8471a8e28043e38d2d10b5226e3f18b930c9a34b23e2c6ed0f89214e35588630dde22244294317908e0c5a449ce83151d223e7418b4c8e233a0c388488b9d022d32381c99b0e0521fe4cd8e6c90ef226c3814873913639b2190cdaf064121a66d788f885e70bcc6c2486785e6361a005c2f300150b261648d8490c70b246c346ab8592002a2a3c5470d551abe2a386ae8fc7151c6c1463d95fa18f2373cafd0dcd0af615e863c8ecb1d9411543f587ea2c822f3c5e716411806456860085bb0b746064161833205820cac1950fc50f9e1f38b208c67007c319437586ea2c822abc55716411a56524869486230c4459046698cd22c5a1edcab307b513be4cf84ee90bf2b044bf455582fa0742237c46f1641100e0bc8402857f1554590417b934e05ea08acca708da36e457e86e705921cfc08a82be90a314242c9806a900f227401642bf900e0afa30ecb15102218723e2c6ef0f890afe15f88511791214e5e482be8f8b1f1415f48519b0e2222427c70d0eb1212e58b8d8f04ea1bc2423c2bd0dcd20c64cf8620894b36e4252883105922bf4373483f962e363c13a874e90770bb431248319b1e2c5c00582750de1201e0058d870ddd1cfe5898cb9024a0c5a382c4ad04511b4e1d080e88a47148c58a466d963e109c38240ed935203b20bbca31147d02d656d8b14806b2c4401a8ae1163a19dc589830d162a19f433d84190cd900d63d487ab02ee2c6c01a80b50da625540bc80010f5e19dc589807f09ba19b424e46d38f5225543d487ab02f22c54336ca6b146217f220cc6d3061d104e33d8955146224b218cc0d1100d06d610c8c20835f06bc0da428d812215b40d14177932e29a445589c9162a106445589c908262c7418c81770519106651f87fd15c20e0c58e441387062c52146c035144a2e320d1c21d1219035e1d080d70519052e1778940806b26a43218a6b0e1a068c51d867b14621ea401a89cf182102d60a58b1d0cfa02d439f8bf2876f2c4c02b8412816b19dc0a58ad5049e19f44a8894f163a103c43b8ab317e6076c33680b50831052e0a586771625052e0438b16802b00540068bb5076d00f60a5829b02a208dc1d0803c904b0f2c1f9895c816302c42ca45138daa297a1a9c3530a2520862b6885716391f8610c87e0903f012458e466d963a2acc42b81be87e30fc41ec4161828a0584224866c901f2c5417584dd1745196602280430cb11f363e68b20901b2c440f083a1011a283227ace9b0daa13d20d7c1af0b511df66a88d53093e1df43664809904a228c5e048058ada20062aa80130872156a362cbc117d22cec36247f584322c5a3f8c4e10efd0a9620282a514251226205850509110e661cc8b1c87572c741ff83aa8fcf2c7c1818a8c8a47148c33047e388922bea3eec29b0b9115c604885708ac72c540bc816f14b217cc2b147d18a1213ec51b47cd88721a9a3e5ce5f163618e438445c5962e16042e2469382a2180a1ccc3ff0d25071e2d58399038d00f601e80e88a6b14cc29a47c79a7e19343d647c591122f222aac555171e10da1fac78907e91f0e01b83768d7313c427b8b2a8c67006401080be821b0434357460d8c661c3430686b9166514de22285330a6e13423e0c70d0f6729ac51f47b18e1a29ea22bc87516090eb622b83ac8c0b2c6c43c8a790c0903360668ec28e0b2c7c180848303d9155e2b584290aad1c0e3818705167639aa316cafd0c591836535870d0c190a0e14188f88f5b351c5e243b9888a28d451f843910c505fe10c8b1682f705dc0bd817f0f520ee23bfca310b16190a341c3330d051dee33b8b188acb02441218bff0ac90dd64cb83748eeb0cd44a045a5963a154c4b485a4820f26241d0810707b11da6049897a841f083c3b88b148ecf22ac5188b1b04a61104114476590ce2144582475994e62f4a3a7cd9b1b611d2e2ed842a8e73228409846a994921aa237fcd511aa61dec3bf8b2c8de716ec17c46e39af209d425f46cb85ca1eea1edc56f16ba0f6a277ca4b09dd1b0652488928d7322d41978a368d6303ac4a38be113c50d8617883608d530e5c27586a88ceb2c6c1818aa0835f06bc33a44e794d6139a354cb510d291a9e590858109a51a96115858f005912ae22284ab16a91a761ab8301033918461c686108d2b13ac1cb835a8d272c74048856d07491a1e5308a41147519be45587ac8cd72c843d483748bb31764590466984de1072066c0cd1d89197e1c68393017d191605081cc8c871c34320ca6b1465117645d88b90cb105560aa845c8c770ffc02187648837) (q (ReplayFast.packedGroup 6 0xb340a184fc845b1c2c3a387490459046658b8b15102202ec58f843902fa014427d8173049e01243f386f5163a021c08c822903d6135c3b8869a849f02ec58f84fb0872108c58d8973060e2c5435f881114962c6c2c5881882fb2c4c33b40bb962e02ec1d685a7164205f412785990b2e0f7458e84e107db2f6c5c643dd8566015c0288043065e14041ff89090c220a4436582e507220e3c0b685e7124a07bc04683ed0425093e1d685a7164205f405d86f3010e2c7412784e114622e321d6c88b162505f658a8a4b132a13843e08bda817713843c08b1d07fe0eb458a84dd00860f7402880bb02fa22ac58d417d8cf605f458d89730c0905f611584c902f90f76589867681772c6c43c89730b4e2c8405d83dd14d216a23c0cb1b086613844aa43dd98060f721d6cc291635060e0c183ac8ec70bbc3ba475d89be278a3adc00b10951d06653839e854f136c15345e78a0206442f3816d03d51b2e04383ff077a1b2c1144143845216ec0a1814083f307e41ab40058f021e1c002459b9342166a0b2c44302c91cfe3868a73146d1b8672e8b1b18121b82395c8ab12dd1c8e7298e671011186e31489fa8327008c01085e8830706040c1861a831306240c9861a8e3b006400d85e88d33032434c46e18dfa18a40dd40bb81760cde59087950bb100160028204817702ec10c8b16834325ac42f418f831e00ca0acc813148e06e205dc72b0e3a02ec33d84e114622e3205dc67716261c7402c8b1f162e0cdc159858102e6026c3ad867b02b22c6c39187510e8e28dc0d088b117b6176c57c80ba82b32c7c45585870b7e05643e886e08e572c5440886bf1496162a379c0510de51c8e21c82f88e3b1c7433b8b13061a2c7238ecb151022292c35f858a8def2cb44b1895c8dc3249421c8102859b019c480427984f20b32336c9c5005919163628ea28c47351c46645e7810e01fa2ebc7951641169e3ca84c28b172c543a088e48b0b2e4c45445779d361bf22b4cbc1111d155652485db146901be177856900dd13d660480ec837739440dd44ed972627120ddc87f0375100e58a8b110ec61e14114430b88022572034c069135d0ac638685d0850b2c5c2d5888c849b2c5c00c8b7e83ef225439f41c78ac2128a0cdc50909f21ff20cbcb11008613742e78bb906b905a60a8864482b72c5c6c782751749044e01a8b1881ef162c40540f18ad607da076c6390df9035e13a875c819b19345c98db9162e363c6cb802d84ea0f82015c4f5138100a62fa830a804f1e3c58b40258afa15dc595400d832e34ac1658b1503361f1c431864d1b722c6469f824d02260a142368b1319722c5c6c7888910a62f2400686511622329c3c7812505fe1c0c729887f01da009472f883d1cce223c2f38b1b1d5e3aec38e8f3f16422c446958cb9162a19346538b13024a0bfc41e8e5f0cf6208c4178f931db2009c5908b150d6a0c3c39a8a4b0cb9009e11589810aaa26946bc8e9b0aa209d47518aaf0d92056c27a86d1142a27042ff85191e9622c42fe872b02d2298406686d8804b065c58a8b2116320a14089800d0ca200944aa86b5061e1cd4525865c804b065c58a824d114e2c6433d85a6801b065c58a8b191642093425087ab001a2c6445385a6801b00ac012802700522c8410d824d163212843ca82b1001a11b45898b17134a00b458f860b1622035c45886e081af2c5c1d0812302422adc2bd8585166a15bc5ae88d301ae0a84391402d96422c6412684a111622c841268b190942044c1428197162a1bdc201887507ce2b545548aaf139a275c304865d0f9e08e456687da801b11b4008800f001a227448b802d113a1cfa016c02d060e2c5c58984f909da10f42eb840b0c5e257458886e10c46047c07b80f10a060e6c15081c6805b00b458f42b196322c840cb8b15049a1eac58d84a1114e169a0ffcb1514b218240ff82b10471169e53985fc8b4b2c7c27c866c850b2c640cb8b1500520094126879f164212842d38b1d05462694559885709a2169448c82848f3f065c58a8029004a1e7c2d38b188f3f1d7c58e4615888a109c30a45e79632179c33d417d82f205f41ad82f10f3e24b2445cb190ced1fce04887f2818f031c58b487390220bea2fbc5f716411186534846090cb008400f8019054620440328b108e2b1c5451a47fd8e1a28ca3cbce5110e51e3e5888b13024a329c65c8db9162a193469586131b1d19961688abf13d9114658a881108a1185e72986168a272c6401a41af835e2c6a27ac51309e9026605080990cc91d162bb85611001036e3cb8b2081b3036c06c83648e7f21543a2464f962e21941be462b962a064426e878e8c37236431c8b1a81db2f3c07687108b5b18f43e38d2c88ef09bc57b43ef9a7e228a0ddc6fd112603b659d8e66812b19dc3d487ab14621ff433e82b5018a2c5c30d8b1b012a2c4458988b7023e18bc01f8842812b2c4433b87a90f561ff433e82b50c362c5c0768a31146a2c4c4aa821b037611dc04a808508560e5c58a80550706100458e895d11be0fba0ddced91622329c33b8eaf1b721e546bc8cb9108e0b2441f8bc90f521eac3fe867d056a186c72f8b1704ea363c39f864f1b02365c1f08c0901da1bb4425832b0f962c6c518821b1ece18ac2d6863911162f3c75d871d11da2c7c588867716262c5c14d838316fa2c7474c82371d46) (ReplayFast.packedGroup 6 0xfc1c986c306c10dc61b88228889b1fcc365880c82870f1c0a1407d963e160421485bd0b2601ac03e83570a1210d4114844d1101217e58e86371db2204c4e38eaf1d6d147e45a883a8053293c014851e805b363c58b885f0059147e28f8b1c80e3047c01f839300e121a61de845a90cf182c2ef406b931a01aa2fac5f51629214658f84290e1a16044278a3710a22c6a346c5ad1a7e22f434648298cf619f415a471599720fbc69f839f0d1b1c5441488ea8beb17d4346451f92ca147a014c0291629217e1f78d3f162a34ac326885b11d5212e31b8bec881f1644207449989322c8241ec30300fd20de132884890671f8c394858b062a158c30c8f5b0e7e1992005c2f3001520b6433800a904f188c43347238faa1c8a40dc4ed005a22e443448098faa0d8c31b88089027285440947118fd228545e889ff0e21204e2ff84fc8c53397458d8af30c51051e0a386051025206679485a3028e2cbc409c5550fce20361bc83148f3f29ac4ca872c8e4728543f685ff15963adc4e384fc8c8b185c32246e78c6e1e7a2c2ce5d0e450c9e5b8880483272bcc30b8e5f03263922149c6e7045a218c4448d8f064e1c542c282930465202e7578eb68e233d6c36dc7290db61c42314c5690c521b12404ce9b15951c46323835106290c763f186db06a20c743238f5b0e7e199220bc7e9082d1b2e7ad86188b733abc388432189da0c8227ecbd10e52155418a83790fce16e436d42ed9af20bb220bcf5b0d950b1616e84171ca60b12007c01f001e13f2311c3ef108e188a3fec2d51e6622fa2c5cf610b15151e7b085468a633d8429846db9ec21b6a30ccf610c311fce7af85468fe33d7c29847e79ebe1b6a3f1cf331e8d1cbe798872e8f83394c43f46479ece191a2aacf670aa916a67b385a886a33d9c1a845f3979e17ca388c7110be5146e28d85f28e2f2f3c38b4719979e1c623cfc7110e310b361668b368f372e4c59b46c58d8a223a364c6c51d4919b65e08ea4890b1214588461b8d92186a176c79b0cd90ba617682e888c7221423144139322104a2e0c2ed0b810cb61968b208caf232c0864179949a195a0b7c17902dd1e6e116889a8f1f2aa45638aa682a7054c11b47878f5e1242342c265090117ae6a88d53041217aa297cb21134a1342231c52f0d09019e7a98f55178e124c13280671092117c2318aac8f03229c59c422d845a16b206dcb21133e036a3a8c5db0ec91aae4cf87388b731c6c355418b964216e4329416782ce062a3a4cb2115aa265c55984d08b732f842dc41898dce18f443182cd166e2f240dd86fd03120bfa38ac2cd1b2d025e4e380970b1115e64d187148abf157c2bc82be8e7f1c6c79445f9932a063a2c4c6d50b110d8e5fa85f8831705440c543379a5a0b346bc866c865b1eac32940058dce35e41648d2b0c7a22246c08b1506c608cc002812b066d067658d8303065a067238ec43517f51a7658d869d046d00be0178b1a83071c740c143639af2271419042ed89aa0cbc176838d06c514462888b208327226439f41898326062453a43218466233c19047238e463a8a3a3c753154d04ee7998f3f0e523d1c7b0858b062a04ec2b146159e661852379ca73133e22ac24dca4b093519b658b86f30cda20a419b472d94961be451d461b9cba2c6c30d83088e4f051c39485a31e7d1c6e26289fc8de700b458b45ad8dce16b2378c04313ed1bbe433888886d3292c1b441fb9316215c0fd46ed87262c8a215c99f08551b965898cb9024a0cda370c2f105de1afc55a843080f3292c03c46df9086272c47b46db9ece1b7a365c3791ebe1862359c38f07fa0d92355cf290fd1195e4b3881b0cad189e58f81730b02189c0818b488d371acc32e422d857a20dc116469785a21942302cf310c090d1e76683468ccb1b6c7ae45198a321c9a30ac5191e99051e0a387268c0b051c7a645f99d7a3b4a2f9cebb0e35179e37686f08b8b1aac377400b80161bba2d4cf930e59162e7c986e48ac73e4c41945559f2a1cb22a3cf950dc90de67ca8832831b0de40c644fd8022203227ac82d0cc9115e22b822a89af14cc46844618f362c82037c06f1639108e217861487bb1fcc58e416f82de17ca153c597054d09961328b16875b209c58f43718b8a2c5a0b0c21d02c10cde1668546832b08740ca431789ea1b82166c63d0fc5093e14d81570493022c10c856b049108b618b8bc4831f29ac3868a3a831b17e41b884eb14920d720bec51b0e31050e1e880d2817722842aa40b588c22c6a03bc0bb00ee1ce44d089a312a901de05d87b10cee02d40a18b17163e05cc5898057056605f421c8077115e04620becb210f2a2ad42a88697134e25520a1c0bb1636225c33e867b045a174208cc677018a18fa05ac0bb162a204435f856311421c0405a87430bfa19ea05dc0bb066e213c58d81430cee19f433d8b13031e1fc402b8b1705662c7c08c8b1702e62bd208cc2c3162e2c7c08c81730b02141c0c682210599050e3868b1514961aec3a18a3b146e268c5ed4119963e1e0c3f3822881770cdc0be805101762c7c27d8439023206440a18057162e05cc2c082b300ee1f9c3c482cc828702ec58f8119087205f402884fb163625cc455867b162e108c0b98581060e040c1168143000220644aa87510f22280a0a1cb17056616040b9819109f622ec3c4809b013a))) (q (q (ReplayFast.packedGroup 6 0x13e419781ad06de1afc525807105a204642f6802f092e21fa0d8cd2d03622ae458c879511ae0cbc7a98f550bde0d841a0849309b20bc43fa81190f76099415b80b6836306c4309880b15d6271c3f486cb1eb61fc418a83530db23abc36841fb855e01c410580b683631bfc53a89610d45035658c80771a7e222c65c8827008218dc08786391e7e2c7c0468e99022a39246dc8b15111200b45e481bb10ee05f40fd8ed90442009c5658bed142a17fc0d884c51d5e1c9475b89c717a21fcc18a83790d961f8c36c816501a906c60468e991c922c6408a8db900ee222c65c8d3f104e2c544448bc910ee010431b810f005a06ec0be8639162607ec1108acb17da3b6450a85ff10221c3479f8f2910f6292c35d8b2f0362202c3b88729138e01c43f486cd089907ee58c8b151022222c589870d00822c7c08784f90f2a2ae41b788d7087e0314168811903f601ac2e08071144a2f6c3b8869a83f72c6458a836f05a2046433d8143143e2ae43ca88d71022222c58984f9065e22040fd86f305e218d449a821900ba101c43542799b72209c4448bc90376033465388bc847701c47a98277178e0c6c15782788443009c30b410f9632043c58d870d0eb1043e58f810f04762c6411084dd00860234020820f96362ecc4b4867d0cf61c3456285870bb6083c4aa8af90d8e281a11dcb2108720ccc19a84c907e9083e58d8973115629cc1ae865b09520efc11c863508c505fe6968b1900ee34fc6538125164216046dc817f05fe0afc1fb8d511aa6082411d85610b32083c05b8bd512f908860208b19162a2c6c0b2c8ab14e6161c3c589a312a904b64b48a92821f010458d800996321c344cf8a73115628fc5208795019e0564004878f1049036e0878ab6811b2c6404680db0f261e44518838302272c643868b150e9619f206dc88b1626036c046806e81b70c3458a406d933e2c64386875900862c7c4458b1307fe1fd43b38515064600cc03681a700e10236046888b16250236046832f025a010c1488391071e010448483d5079e0f4c17280db07fe0cec0898b21010e0a9c3c48a190abe166437888c504260abc14c84c2825b2c5404c80db963e036c30e8b2081b72c643ca8b1f0c3a036a046c08d163601045fc8b18811b2c6c58c812d011a2c4c445412d8e1a1d62046c3cd011a010458f8b21010e0f4421c858107fe04b41998335077a12e4263878902e20594069810307420f5c209412d9642010458f808707a2166421c8581054e010c1ff89090b9e0a4417283d3079e0f543d782bf04421e240f08ae501be221c036829902460c6c0b58479025a1ae413e844a8827031444343d1964210e42ac850d07a60ef448443cd96321c340208b190f2a2ae440e899f16360564067851714822c6c020872b08cd02360468b19162a2c6c020841b176623fc209411396321e54089849882872c64414408d96322c5437a8b1b0eb22c7c046861d1641023658a8b19163620c44a4867b0c3a17da020c041111601f658e830d162501be58c870d0e66252433d874b0bb62f6c396874d0f45010658a809902862c8458f8041163a110458c8077011a222c5898f3f1c9204546dc8cb91a7e209c58a8889179221dc01687971d3606ec40880870e1a0ffc4278a4b0d7e397c35d87cf0fda1dc42dc80710d9a0f34794806f00f90f3674d863915960d8c58c8b1510222e6438686bf14961f3c2c683290e4a155418a83790fce2cbc6058eaf1d6d050e58e814311160c3458942ad96321e54386836f09de10ac3a6853d17b5050e58c87950bb22c5458e86e107fe0f7204ccb1909c21162046c08d11162c4a046cb1d00820cbc1568b1512120b94021829116320ffc0a185a716420a9c0f9808706761ebc3c4855f013216643788299101e023415d409985ca2c8458a833b0f12157c04385bb0f5e0e441c782a700860cbc1348a1909fe1f4c1e683d10131130e26e81e503f2080222cc4e70cf50e9e0138644855b050c58c84e10cf6139a0a1c041163e2c74156832f07fe0e9c5908581087211642cc859702862c7402083a708b22c6437a88110d7e1dec2618b1282872c5402184dd12120a44445838f07222c4c043833b00fe1e2433c82bf028607941e6821289872c842cb8599163e10e42c082ad065e12c42658a4b006619643c487550abe1454424826506ad116658f8b210872160416043a7963a2c643ca8b1f0c3a1762020cb190082213c58d409984260a644074041963a223c2618b1916422c6c1ff887912e61164043804116322c6c614888e80832c5402184dd0f7a24241ac8775116a0ccc1de85bb0f1212cc3d78041074e15fc04c8b3e8f7b2c642708b1b0f7a2552261cb190f2a130c447c88f1636213c58c488f963e223c590861d1639223e58d8b19109e1e5458f8b1d0c3a1762446caf3110b18e456548818d7e10c2374c9a50dd1157e2af8b20825304a45954459962619da191c20d06461c3458f851506ae08dc44288b508b22202442cb1f0602066c2f0847b02161aa2440c323041a00ba3d3cb1f0b0210a44c687a700d5170658f842709f2263403588b7035618bc5f785c090ff2c7c3f588c10bcb05ac2f24731811a1cc407282a311f9198658a8a530ede198243ac04511aa3ca2406c045143509de7a98f550bde236c24980b704ed0d8658e8ab916e62f1c31a8935030e) (ReplayFast.packedGroup 6 0x6c408787ed0faa2b2c50a8eb70bfe271c3928bd10fe60c541bc86cb0fc61b643688aeb00d6363a046ce49163204546dc80770082032c4458b13005a2c7c27c843900de2c7465381251a7e32e441380671a5a0b345e4887700123a6419785811db23cfc31c870d0c6e09f472f860b113e043c38c89ff1d5e0a6456587ed05fe0a6c1028b7c80d734b40d340678012222c02080cb162600b458f84f90872137419780430b02019c2c985a5074214442cb84cb0b32150c216829b011a02f406488e90d6607b4342806a80cf3abc79f8ed91e52032c31c8e49163204546dc80771a7e222c65c882707de22245e4887700822c4c092802d163e13e421c806f163a3a6413c8ca7073e03343cb86370e3227fc197870d0b0209f472f87ed1596212c0bf8b2f0e52002426e80431d6e271c3f48547062a0de4365829b0432089c0898599047609dc059820700cd044e26e832f0086160424881ad00c608ea046c07f03c2017c1c24063856e1222004c04101962c644458b13005a2c7c27c843900de2c7419785810e1a1e542a280d10a9a09a4031806100be00243058515074227b4127838480df0cec19783b507660a9c13487890b32058a016cb15163201bc58c80770e1a2c5452588110d7e1f3c065888b16261aec3b880710d9a3cfc31c8e49022a36e469f8cb9104e22245e488771732083c2cf802d0f2e010404685690e3229f4022822103123a64565884b02fe17fc39280271db2084c575880b1d5e1b444e386d917a20992037c06f0f221e4c518811284cb1f8c0fd4189865e0ffc1e4835b09620622110cb1910222c7c2c0888b1626032c02087950a92153422982ad0de61454168832f09f20464017420f963201dc3868b151496204435f87cf0196222c58986bb0ee201c43668a7d008a2e6472481151b7234fc65c882711122f2443b802d1db23cfc58e8e9b03763abc2c6851b0faa28542ff8725041e088475b89c709fa2f4419787f311aa0c5479484168443222c1d3420f963e222c58980cb163a01045c383ff0b0215242a682ad0dc202440628515106a041c07240cb96322c6c065884e83f71fcc06ac6cb01a9032e107804101960cd426681fb04422c6c26e8043176603142008402849324844aa420f83f613740218b190492083c58e424f85461a5a124c1fb11160c34589422196362c643868a4b0cf619f42ed851684272c6458a88ab14e6126c4d189a112a907ee58c8b15163629cc455867b0cfa17f20e5cb19129217dc33d41a7864a2c6403b8d3f1b72184c6a8849f040a069c0d2824882c70cec26e8043065e0ed41ff83b312120ddc14887af078e0f0c1c783910426058c0f24189963e08643e6417f98163abc75b404180822c5a0bec97312b9043e6dc8ca70311016e58c867b0cfa13843bf40418082016c58c84e110da255206ac3790629023665c8d3f1b7200b4110405b9632010402d80d5022a043c31c870d0eb2397c3848f3f011a392474c8b1900ee1c343ac8e5f1b72222c65c83ef1a7e1bbc5e4889f0dfa18dc38c8d8f16260494653868d05061fb45658bed10bd0356020810f163e2c6402d808d0f2a2ae446b80d502fa0b7c2728bdf131a05fa0d8cb1900ee34fc5898125197236e417f849f049e08120bfcb1917be1c343ca80cf1572222c5898159133e2074343878f15a2143c26c83cb05e2215c4ea86810bc228ec33980930c6222d451881df04a61d344fc81e1039619420bec041011a3a64087805b163201dc4458b130c6e035469f8ca70e1a1e540678ab91972049431c8f3f022a39246dc8f290eb201bc0ac899f103a397c69686870f1e2b446c782930e12227c233850f07961a3437e87190d461a0414186350fda2994565861317da2bac19486d518162cbc0b28eaf0da105961a387e90db6199476c86d881ab0ab458a405b963e043c27c832f11162c4c06a833b03622c8421c858100b6169416f898d07ea1e241d0859909960afc216855d00fe078404e808113da08dc0fd87a680b72c6403b8041021e222c58981b11642329c76c8b1f0b0210e406a8d3f1972209c092870d0c6e0cbc31c8f3f011a3a6408a8e491b723ca40be8eaf1e7e043c58c807711162c4c0d88b211db23ca469f8e490082023474c8639024a32e41f78279022a36e44138889179221dc31b8ca7073e03343cb871913fe2c7c0b28e5f0fda2b2c5f68a15165e1ca430585810872035426e804309f20cbc75b89c70fd2151c18a83790d960a6c5b8822705820864256859900fe20f413b823b075a2ab4132805a82fb34b40bf82cd179221dc0dd817d13fe09f472f87ed15963abc14ccca71db2222c65c86371b721f5450a8b2f0e523adc4e387e90a8e0c541bc86cb0c321df433286d90da22bac3098d8e84fb161c4aa8bb30f221cf4501836d158506c606a8b19111601040878b1f0f2a2ae446b843f036209f458985a5131a0e8458f82df067613e419780130f0e1e2404e80c1100602044f682370f4e0adc0fd427d8aa210844da895483632c6403b8d3f1116329c3868795019e010458f843f1572035465c83ef1626049431b810f0c723cfc0468e99022a39246dc8f29133e207400485d902b21e3c5688e5f0c16004c6c786ef0e1217c476c868d17920a0c44f81bb0fda1c6456589ff17da285459787290362267c58f8b1915721e5446b888b1626)) (q (ReplayFast.packedGroup 6 0x84a034cb1b006a03144b9895d080219dc5898b110432160421c8107163625cc33d867d0ea600d4062895d080219dc589802904322b9c3b4805b163a1ea4383856d00d205d4331853d01d61fbc58a406980d211c423c8103007a0c1c05883a1162a12cc2e186b508b9041e122803b020616ac133403b963603144b9895d080219dc589867b0cfa2c4421c8175020e1e0413e89550e1614f458a803b00861e12083c17102d62c742b68091100a00e45068107023a0b1c41a40fb980a01ca01dcb1516e2004c1de85810cfa010c14d8219001205d40b580fb162a2dc41de84dd053610e4009827304da09c40cb80d104d208a43d784f709e202dc01d419784e20a6c2c082190c3a200458e8235025a065a07dcbff163a06dc3c0827d01f6002429682ab133e1a2c4aa40fb81f60dec10b40fb962a19f402184dd04d21ebc234845f133e0aa433d80fa842f19dc0968b13018a1bea0fac21b04322db410b8b2106ea2c7c588818b09f60a0c159825f0cfa1d4c0e881f5163a15bc5ae83ff00a21754513869907490a0e3508b12833f14bc495856f033d09fe299858105b109f63c084a084f72c7449885fa84f3289c0814277962a08dc1d08257101a210a132c4a11641097e33d8b1884ab085412a424f851208a2122c11f0cfd08ee58a864d1a7e34ac11d8dbb0cee2c4c65c8ca7024a0b7211dcb150c9a34ac16587c71a7e18b440d422b95661d1a110c29b02a20e8c3c68a84842716ac14d869300c9083e10d8ab682b326540ac41df89b60a720e4c29b0322072412f41c5875a17520dbc4330b222fca0d9c019003e008403241b1962632e4092822c835f22ac5348368835b0cbc43540d5949603520d3cb1d06ee0e62084c10907b9068612b8b970fb5062616085330d222c7c36781ae82ff08d41c24179915629cc4aa89a30f1505be4b9895c82c71a3c1ca827e82bb2acc35a87a3075e1f641c3848713f1056637a8a4b0f65043e276810e82872c5c2c08ab6827b2c843d5865282730454588413189d62c441c0839706e62c5203bc077162104a67248639094a1c2208ac2a30536114c58a41138616037a087c23305f903de6bc884705920fbc4448d3f162a34ac326885b0641035658a829b09d60e5c23240cf9632246a059c63d0f9223ac6bc80b30c59033637a870f120d032e58a84dd00860702064c08b023a1a22053cb150536010c26e849d014e21a40e240b380ee34fa00ac56b002902c605580b0813302441508573048501de03b8b18811b04e40ae812880fb06dc122402d965e00b2014cb17163200a400488a10e1a04c42cd89a312a9010658c88a1028606ca014c02911162c4a014cb190e1a002458c802909c2201c4aa402980522c740048b1900821e94430847500fa25943df8093018a19f404685930b4a0e845f785db12260e143ce82a315f21942046c67d10c22fbc2ed8baf12261adc1d8407d96321c340048b1900522c6c3d2867d0ba100a658c870d0051016e0fb89548053002458c867b0cfa016c03e802906760c9c58f407d80122c6c58c867b0cfa174202dc4e10d4900a60048b19162a1bd402088110ca21e443c9858f00b62c5437a8451163a2594408895d12ea00a4527817912aa2e841aa858280b7016c58c8b150dea010440886510f26002433e80f680df2bcc035405b9632002458a86f500822044328821b0f2a1e443c9806f00b610bc58f84f90f9a16d426484cb1632255406285810012122c0368045120605c413d837680b7163c58a8b190dea06840b78a590d7e08ac35d88550ede1dac2fe85db14e2089402d406f9632002458a86f5102219443c88793163625cc2c78b1510221bd40b786bf04562574437845d0965010600480410f622c62035c6390ad1019e2cc84ff0ff5010658c882f10462efc00481a1114229240358b1f00820024033833b064d01ae58e84cf0f4a209403589a1148501b633d867d12aa176c42a88f080d72efc33e87f912aa176c501874d147d019e5248b1911422efc58a816f0d761cec2fe867a80b70fcc37b404196362c645398009177e1b044d189a112a900b63f987e901a9002658c8009008200b458b404196421e542ee402d8012016c4458b13008200b40658067163a2c6400484e107d9019e19d83b507660a9c2dd878902c613fc037402d8012026458a4009963211bc58b888b005a2c4c004830d1d310026035806700123cfc7578637163201dc69f888b194e0e7c08a80cb0c72213c72f87091972209c1f78b13024a3b647248db9077601b476c8279019a1c8a036cd2d059a2f2444f86fd0faa204c4e38eb715961fb413a83e10e2a363a035c0670c6e2c6403b8d3f111601046538159022a032c31c8009109e397c384802d00862c7c2c08cb91626049476c8f3f0e1a39246dc87950a8a1524296854d055a267c14a878f019e0a94696868715a2363c149882508ce1c5444f88b5116622c41458283018a19ec3f681df0ad21b9c0ba89f9122204f403185eb0c262bac3368eaf109605fc75b85ff138e2f44394831d0db21b4474c83ff076a18440364067805a222c03e4009805a010c58f8581163201dc69f888b1972209c589812500823b6479f80cb0c721c3408a8e491b720cbc27c843909ba01bc58e8e99194e00240338d2d059a2f2443b8eaf0c6e09f404683bb1cbe182c794873f113e) (ReplayFast.packedGroup 6 0x267c5598bf100d2392458884a51b7200a40678b1d00ca2c646bc8d2d05960b2441f8bc910ee2c5c13a8d8f1db23a647948677006a2c4c65c8b071e7e329c09286af066e2c9c3cb81bb0c2e1914373884b13fe28545978cb9162600a400980cf163a01946dc89691d323ca46bc8a93162e09d46538b11024a363c3578b2715d61b5431b81651d5e1b42034c013019e2c740328b19162e2acc15c899f154e08645888a4b10620e0427786e90bda2c6c45989eb163e03442958529018a19dc33d895500d22c4a068cb1900260194418870101a2033c58e8ab3133e2a9c2778a4b0bda27ac58f844f070222cc45a86e9162e0ae410c8b111682038433b867b16fa2c4c544805d02ea239c118891081c32c64009806510621c0406880cf163a2acc4cf8aa709de292c2f689eb163e113c1c088b3116a1ba40148b1704322c444b48603047e210413780930cee19ec5898a89005e075400181e881a32c4414d8110819f2c440678383162a004c35a8b1907022f6a067c3ff002601941c18b151496033c55980290ada267c5888bf108621ba42f682f1163220c41c0870109de2c5c58d88b51166113c10c886b14ee27ac58f811101a218cc01786a1162503460148b11012215b44698219162d033e1c18b1900522c442b680d10122038406d83df0fea033c08888d3137104460098b15070222cc45884a109de267c588811512aa1d343d140e187fe2c42068c02900262c44048856d0a9a14ec068801b003e008c46982a305362c5458c83810e0222cc45884a1008e12ba068c0e116320ed40098b110122267c068811105362c544188a4b07021c0445a844f019e031433d8035163e1d9c017811d141904460688b110122140c0148b11012215b408881a30f8504460098b1101222c6458a8381116622c4111837704a62382070cb19162619da068c3ff162102960f086d280cb2c64052802900262c440328b1d075615342a78381162902960528065163a004c58888a107fe00a4177885d07560ed429d80d111561fd445a856b01c200d458d8b1105de0ffc4358b1f00ba2c4431d8b150a1213ba070c021001e04442f1406582262c7c0328483163219ec009867d056a0254214870d0cde2c6c180810708f614cc0704107962214240cd86bd0c92147a032c029020e004c5888b13163219ec33e82b5012a03140898b1f085215ac09683a10cde2c6c58b82190b02045c0328b13056a19bc58d81170812102c58883a1163e0454150829705a2120412689ed0fd608dc0ba8251048a0aac31788b10fad019603286df070a000c4b483ff0c5e024c5ed8ab302f607a208bcb11116e08dc032811705a20452096c0290ad62c440da8b1682272c6401a4109803200742ef41078cee2c6207dc6650db503e64d4864081c32acc4cf8aa681b704241ef40a5962619da009cb1700262c7c289406384320e4c1c68212807734ac69f8ca70149004e58c867700262c4a01bc9af023a09c41e082ab0e61004e10c81431632004c58e8b110122187406883b50ada00dc2c0843907fe00d448d803b004209c4007824e807721fc11b812716ad004e06d8b190cf619f401b80130872160410c803b162a2c440628677162601a415a87a900c6089c197830f045605d40ae89f9122211fc07d40db9d5e18dc01d80291af2160410c8b15163200dc0248b11047636e469582cb059222245e4864d1a7e19dc16787c10f8a1c0c31c871712aa2c4c09280351e7e329c65c867d0cf6031411386f504ea3b6421c80131b1e050c16285690faa28542ff80db098a1f843928a31056a170412b809b135e09c45be826309ea24dc1e2813902ea3a6454a8acb1d6e271c5e8805f1cbe1ffc16940db8cee2c4c4aa800100c619f433d832f09f22acc52587530f02215c4f383b1060e23ec4818aad092605c44248357052e14e2034c7a900c6292c3a986b5061e08ac2f6817513f212542468493122209b42d580b70489017e1628e9915963adc4e3861b0da21b643f18f5b0d9614c418a840d09d2392202dc1ab065e08640a1897310cd00ee5888037065e00a414d8b71043200dc27c85810872004c01d8b130676016c068852d0452005402f87e504861f740758ab3133e09c45f884dd1056010c0d281e500e204b402e405b806e00ec589833b002616040318b71043213e421c855b095a1d142b38229107a0c640a1805b08022ecc19f8aac80b7016c3b4804300a9016e2e781f309ba010c11b883706b900ee58c8676805300a45884037963200dc4558b1a806f19dc5898069056e0abc1688b1b006a03144b9895d080219ec33e8b11005208642c084390ea600ec58d89730cf619f43a9806905a203144ae8b1100522b9c3b4805b12d6258c58e82530f521c1c2b688050f1e194415182fb02261d5c07580370cc20e245398ad10ca900ee01d8227048a036c5888227006a031410c85810872094c3d487070ca20a8c0708123063611e42788943122103864218107070a00e4400808501a208a206dc60112aa1d94178885710422c74048838307b22c5437a80e10546244406d827704e6040c1f286b881c3024411382190b0210e45ff8571070a16ac07c810280d32c4433b8b1b162625cc4ae840100d213dc27880e10de62c52083c911045e05fa070c0c50052091410c8b710536010c3c2805501c20ef43b48bd50b9e)))) (q (q (ReplayFast.packedGroup 6 0x86433b8bb3153a2c4c20080c50fa204843dc8627122100f610f8081018202242b680db007905163f181f1028a1cfc3328618802f02441108b208023004400b81a682d300a40e5414583f6075c2c5414183f607542d4405f9d8a017a083c4f9020d04d636f8b10826726540d7412383922c52084c01b021104861228b10801f008400741178b022cd459040f58b2e077a077c3ff1621019e15b806681a300a42d38b208197034433540c98432004c4c740b9910a1612037c06f0c5102be4468584815b00a420f40a780ee05140a081330ade065a050cb1d05d6067a012c0a10802085c58e8ae70086210c3c280a7004a00040bc402582a2048409184dd0086089c14d87af02d207340ca80ad04060ef41148025102a03d40778260814f0e842e783bd032a187a050c43908022c5414d80c9042e2c7457382270086137412288430f0a048c09080a70f5e0ccc1ae87bb0b9e02e405e823702a2032c05080af026a009408b84bb08f9085e14d80910575043e6bc810e84270d9c03442119a7e22f4176420d8e4a07543f381fb83f60c52004c009162107ee2b1801306f100c60188b2083ef09f4590402d802600b20f8c01303f507a62078b2083c7004c40941d78026151a0eac0130aa9051e0098146838f004c40c41c38de62c820e0c01308c106ee1428b20836f07dc5904095812a2c820d4c4191641069600982be83471da4590419b8d622c820cbc5371641061e009855682ff0f6c590417b80261a9a0bac01309a5027e04f8b2081a7004c069407580ea2c820b8c013184905965ae8b2082bb255c59041318a7a2c82097c917164104b64528b20822f004c1604113936a2c82088c7ab164103ee4cb8b2081f3267c59040e18026123a06fc013086d03464d98b20819f26dc59040658f522c8201ac04905b500c60098748803f2c7474c86e71096298c3884013803e00c435a801314622c6433d40138026267c0188a4b0bc100c60098b11162a0a6c00f80eb133e00c428480d1116a004c4cf801f01d62c54588829b00620384009899f003e03ac58a802916220a6c018850901a222ac0328b1b019e2c740f882f11566037c58b82191082010c389850b038204bc01a85050286116c4b483fd080a2c3201ac0cf163a2acc01a88e3163d03860e18b190e1a113a068cb11147a28cc38981c280cb2c4c3504031819e2c74559899f006a2a9c06f8b1100522c5400f853301a222d4455803105e2019458f80e10d422c4a070cb1b053603ac58b8219108201740a1810910d623a4038840b0812101427181c715a501960678b1d156600d44714031819e2c74559803511c603444558b1b019e2c740328ab3133e00d45538b11162a0a6c01881d713ce253c5888029003e03ac58b8219108214cc0678b1d156606fc4228553047e0844295823900060382018cb1f01a222ac58d88b5019e2c74559899f006a2a9c06f8b1100522c5414d801f01d62c5c10c88410a66010c27581c3144628740e080f912d206fc422853f0fba0d5c07d8b150086070401880c5070903ee34e8625046e01640f1831281f32c7c58880290536007c07582191082116c0d480af02d60aac295847881a3033c58e801300ca2acc4cf8035154e037c5888029162a0a6c00f80eb162e086442080431e5203ec3898a3509d603544e181c11a7e3d543ac80f916363cfc31c80d100261c4c00f80eb1622267c51a80f9163e1d6458d89d309d600a414d8b17043221040678b1d1566008c18081111622010c014829b003e03ac0678b1d1566110c295823f0fca211421a85b0822307b408586a912d2154c48a895c81a33a6472f8e49162e09d46bc8d2d05960b2441f8d8f040a1eb43e48233113e1bf458d8129163a3b6431686dd17ee1fb43738acb13fe212c3928a15165e1f9c1a883150c8e3d6c3f48db901a103ee0098b11133e2c5414d801f01d6070c2f040df80261aaa01ac0131632025200fc0350026033c58e8065133e2acc5f88e991e5200a45888b1704322c6407d8b19162e00d400980cf163a01944cf8ab316220a6c021801f116a1c3433785e10c8628dc58d86a9163e142419882f10b02278406f85030126022c04284350f0605c423c818711b903ee58a8d2b149610c441883810e0213bc37485ed05e22c6c45a88b3089e29dc2e3886b13d62c7c65380fb162e174c142817300420c0426b40fb9db22c6c31c8e5f1c9236e46bc82cb059220fc5e4889f0dfa2c5c13a8d8f0c7a1f241f087ed1596212c50a8b2f162204a437383291a7e1934350862d01a22c4c65c87e9024a183c07d40df8cee2c4a00fcb19162e033c58e8065133e037c27585ed022200a410c8013133e2c4400d801f0046084c292852b0e1a19bc0c7844f01c22c6a088c0350026033c58e8065133e2acc5f880df09d6277c178859d163219bc0888b1a81bf037c062411196220d5c04580430536044458c86768223140c58940df80262c640888065019e2c745598013133e2c445f88043006a0d6c17889e113be0d740148b19162e018c292852b02262c745598b1100860a6c06f8845129d044e1c98b1100860a6c4cf820d06ae20e409880a10c861faa088c84f1635038658f88390fd6179423d40d1963618e472f8e49162e09d41f087ed159635e40ad8aeb0c6e24ea034ceaf0c6e254a01ac013163202540678b1d00ca) (q (ReplayFast.packedGroup 6 0x1c3442782f3163e3cfc72f883f00f23ca402c8eaf0b5a1f24119832b0f9600240148b1704ea35e4179883f046600145e382190cee19f433d8b130176050c0708e490f2e010202ccb1700b222d4588803f018a19dc3ef814d0c5e22da02cc059134626844aa4059803e012c79f8b1f109e1c3469f80090e7219dc5888e5f025239241c9803f005235e4179883f1db218e458b82751b1e2c4c65c811f009a042431187c90466227c06d805900522c5c13a8d7905e620fc6c786230f9208cc44f80b30c6e3abc31c8b1107fe3a6437e87d503c60384109405986ba210c35e80c301fa0304082819d06e1007e0258005003e0d5c0048b1704322c4458f85810a0e05cc13580c50cee19f433d8b130bb6015c48880c704e6016458988b700e20484205808880b308dc1618331007202cc11b869d060216fc02c401f80122c5c10c804b163e160455b8b130ced002605980950ebd001676c8d8f01f22c540048d7910fa04345258f291a560b2c380812b04ae2c44062867716fa19f433d8ca7160e2c4c65c82a30bb61d2c31e86e5000a1abc070811d1b7218844508bdb10a61f2c5938e5f1c921ad43e0806f15e62bac02586590f9e1b2479f884310b20ffc00f410d821a01e40258b1e821b0434067866e821b19dc58980c51622047458d8b170c7e0b4404a81151395041e11e8b6f048d03e605e8b1080831fb402040df8c6e1a7a06dceaf01f103560ab829b1506076205fc08b032d012e0258b1308d9012e083802901be3b646dc804b1a7e35e41798d8f162e09d43a7875b17920cac06a87cb020e086405986371d5e168c4ca8b190e1a397c58d8a6b1622227c3cf8a370c962c5445a829b0c7216b438b80d70fda15a43ea8a150bfe02fc58d863916222c546968e5f016601e406d40bf9e52071c0a380bf1e79037e58c870d14d62f5c72440db8c763cf474c80da817f050c0348acb1d3215b41ff860d01be02fa020c0b30bd218dc38b85690081035658c870d063d012e02580130165012e58c870d063e01dc0838b17162219dc58982b3132a192c321818f116a13ac458804b0ad620ec0da811b02322c4441d8357046e189403882e7018a25540e982530e39012e58b8677162226543218b130c96063c27588b500ae02cc06a879f072e03ac58a829b027e02f41ab8625009608dc61681dd03ce199a083c2f5016503a649b89af06ad034e17e8b2680f32c64757818d0c722c4407488a11c9212944558e5f0e1202cc31b8029018a19dc589807902420ffc74c83bb072635e465c884705920494653822d11123b642628b171b1e09d43e48233113e1bf43ea8a150e3e36e405986371d5e392472f8b1704ea32e442382c916222c4c0928ca7045a22246c787c90466227c37e87d5142a127c1f087ed159601a428c81410fce185436c86d115d6056c5938b07021a012c6954079805235e433b8cb9108e0b245888b13024a329c116888901d22f6c4d1870d031a18e44508e49094a22ac72f8709116a3abc2b580b308522c5c6c782750432034c0da87c9020e08cc05e89af113e2c546958db9078a03e403c8e991e7e036a083c237020e00ba09ac35706860d2c0aa40e9963203a4588870d0cf619f42ed874b162a02f43218851162d03a6588870d018a19ec33e87df01d21d2c58440e9962200fc00e801b01660e140748135012610043618b4312ba244c2bc8248831b2c644278b1a8313047c01f814d818a210a099c0c5024103a604883ff01d102f614d8b7c816b10042814059955a0e2c5d984010319004e58d843302662c6c455816f12d202d402c80c510f22c4417a8a69132a10cc02187851632272454e814d033e28fc0128607077a1a540b385bb045202f4009818882672c5412f8132804b2c4433b8bb31626031401240279a7e009a0c9cf29005a30a479f416782ce2c7c58c8b1b032630a458a4193963a0e0a0b3cb1b115612c426584c9163e2c64573816f162203144b48167163619dc589829b0086173c61486ac82cf065458a41398ffa07c2089c569101103e638b85f30c6e15da077ce9b1d5e146a06bcb171b1e035a020c9ff02250026004802900822c82027cb1b0726013a059c167163a02cc0778b1101222c6407c8b151496178406286f9147602545ed81310d6a1d3439b8139090a148a059cb190cee2c644278e5f02ce2c543268d2b1622363c05982cb0c7a218c0148d7911122c5c13a82331d3636e41f083171812171419587cb1db2292c2fc8f3f0e022c1c0ad8193015e16e41b181e30b122bac2cd88a10af2255201ecb1d051a0ddc01e8228822729bc10640cf8226033c4aa41cd88de2c620b3cb1d070505364ca866e827f05444ca80d50bda28440b340e19b720f8206fc2eb071a02442b6828d008616741ac88b50662138c255837707c602442b6821907ca0fa41e280e101be053409f82d683971ec47248db9005235e465c8847059222242d18725163a18dc7948e991d5e2c4c0928bc9113e1bf43ea8a15005a01a456587ed194e0842078c21901e1072658d83390ce906be021829b03220cbc26e87b6834f010c26e81e50a8208da0cfcb15053605244c1419784e208f20cacb1b0b0e05e206dced9162e09d46c786371d5e35e416582c9107e2f2444f86fd0faa078c0348acb0fda0f8431e87c8811307f405b408191562c5c58f81730b02) (ReplayFast.packedGroup 6 0xcbc757860b07fe02442b686370df2292c6958ca7024a062402c8081008a00d43b680b105c6058c12b85bd026902c631b864d000e2c6c31c8e5f1c9200a476c806f0db20d22040c007005219340298b1b065e18e472f8ca7024a392476c88d500de1b641a4402d80a6182c1ff80290ada18dc58a86f9149632e476c8bd10e52051436c802d1636001c22080530c160ffc014856d162a1934695832f0c72397c09282271c9235e426a82ef02960b8c3768bb51d5e0a3c0408345026e363412a8804805b3ca40168b191ea63d540c4800f01622d8c1d0876d006a01140a640b7800e00a431b864d163618e472f81251c923b6458f8f3d0b461c9405b8ed900d102de5e881450db23abc1a440799d3200ac03c86370c9a001c58d86391cbe049472480291af23b6479f85a30a322c5c13a8d8f0c1e1854757813880f32f4403c86d91d5e1b4205acb1d1d3600ac0498b19000e2c7401480111d3619340298b1b065e18e472f8cb9024a39246bc8ed902b23abc58b8275010e2f6c6c7825305aa08a403784d50295024e76c805b000e392472f87ed163618e4336802b07fe02442b68b1500a60cbc58f8f3f0c162f443948b191d5e01e400780590da21b647618ec51356163449f876d16e600d443a802c811320146c640838dce03ba01ec029163a00441ff803c80f72c6c197808280b736e402d80291af22c4465381b101ad018e3a08b1080b719dc58c4053800a2c62003cb19000e1ec458f400780a6001c58e830d0cee2c4a029c00f000e2c7458a828114b2001421c856d00c6014c03d8175034a016c58d860b065e13e458883ff1142132c099805900660ddc12988c3005e095c11c867d0cf61d4203dc581162d01b60148d790d5e36e459340538302014a031c6771625016e33e867b056100d658a8523006a220a007c219162d001e0028ae716360cbc0af8007001e13e43908b1680b32c5437a825d09820dfc1d0804501b9014e58a8a590dea06142fa81ff006b03ac0de400f8f622c7a003c063162a29640078035000a165c2cc800700520a0437a815f12ee2c4c4b689750ada2b9c58d832f10c229ec45084cb09622c7c58880c50cfa19ec019844107fe176c5da8a4304860aac1518297073a11ac14f822500b2212417780d8801f001c0318b150502296437a815f12ee2c4c5738b1b000a29ec45083b9163e2c4422083ff001e2c6c22084f9005215b41978307087a16dc029834d176a070403d882a801f01b412981c1001e016a03dc07b0481018e1c180078f622b9c58d8b11000e057c4bb8b13163e02f402dc00500b62c5a01ac8170371001e58a8a590dea133c4b28bef114219f433d897512da17f42ed8a6115ae2e640dc8355159a0e740038b2c80372c4c58c805d00520a6c10c838d0726018c2e5856f0036024c27487dd01d1006e0028b1300ba006c13d802900ce137419782191622089c021829b0126140c1fe80b5071a189417880f30216154c2d781bf011203341238035128613cc041851d12e605f44648777118e1d840e78304816b0014589805d012600a410c829b0b92007405e8236811303ac57888f5088a230202ec067065e00a44b489650e7a03d40f98b11071a0e44031813700860a6c2b08bd5016a212404582af040208da00dcb1104f60014589806709ba0cbc113804300362e3c00e80c701ca04dc13685ab149218941ae82f101e6042c1fe80b7037e2304279870d010614740b782f714f223240f7877707f5006e0028b130676019c014821900ba006c2b080c904e616ec0428b5a80bb00140448b13000a0cbc10c84f90b02009405e805c811328940148d791972211c1648005162636e43e288891792022419d8e991e5218e431b8ed912ba05f40d58e5f01da111c22485bb03c20edc75783bb13fe3cf458f8ed9039503b60be8e5f000a0be479e8b1f005235e465c8847059236e43e288891792022474c8f290c7218dc76c8eaf077627fc0e540e58052086458980930fba0cbc26e80c7003a2e3c14d8043044e019c5ad81070a4e0524256807f01ca0bc41708553046e24dc33840e58b4203b4072823681db2c4c197862506be1a0c157836a81270cbc26e80c70536010c11380670126022c42287a105e20a1c312835f118a0d5c0fc83a8818f00a410c856104e6018c5ad8093108a1e845b0401d80ce137419780290432006c2b0827316b6024c42287a1018d006e038820b040e0e4c00e801b0032089c25181a7016e1024274893708490396338893709d1038640481830fa9001e2d98823000e1ad43b281fe818f0bc447440c381da146a05dcb150ee6048a059c32f044e13cc25b80c9109202dc1ae40738b3200a42b5821d029e165403982e9098e2a1c0b34095907603c2044c7cb10ee2b9c72440818b3215f40c340798e520512037c6151e52168c393872f03e1016602280e480832c6c5888085016a05f200fc0411636007c1998b15159e2eca020c01f066601040248b1880832c5416d819109ba0a6c02181510cce2c64567867717662c4c02b80bd0dd62ac200fc01f0082012458c404185c22c5431582db0536054411b8b1916f9007e1708b1900822c6c2238001003d010658a862b05b60a6c0a8823716f9007e58c8c290101002658d8357121d0016002884f163500160048029162e09d46bc8d8f0bce3b6400f8d3f0096))) (q (q (ReplayFast.packedGroup 6 0x21c00e80d30192139a00bcb1100960cbc26e804306ca0e341ab83a1011625f2006cb111632007406980d100e6010404f8b1d001a005c2738b14801b2c440258041163a0b94175807b007a003400e8b1901a6027c03984e6801b2c540cf804305360292004cb11001a00ca001c02116222c6c0258b1900460cbc2808c1f00a20bc4020807b00f22c742b782e503ea03640018b11056600644d7864f078605b4382400380560a845888b1903ea01ec01e856f00822c7403980d3003a2c6c280832f00ae01dc01c85650366234c2d580810012197c001803f03421e643aa84df00f900ae5888b1903ea01ec2b78041163a01cc069801d16361404197805700ee08dc1ab80810012000c038803f009e07f40d087990eaa10242058ad30eb9008602580db16222c6458d805500922c7419780c7121206b400e850105660a8c010819902da085437a81eb0ee2220c069807b006a01142b7802b0c22193a010cb1116322c6c03780550092031c58e82a1052e0a1c0d680910566015c03d81f50ade0f6401085ab02322c4458d80570042014403b8237008e1074046806113622c0a06dcb111636015406381ad003a2c640248b1d0122015c03b80d300f607d42b2856f0b5600841ec40d996220acc137841d005621c2011cb1105de207c3bc402196360cbc011802101fe2ac2063cb1900e6201c4aa408196361404197805706ae309c5ec405596222c6c1978b1500861eec040805480df2c4403780c681af185405a408f8ad2020a02cc59100b100c658e808f07e1001e003803081a7001c1fc40cf800e0732053c007014d028600380a0819b001c06740cb800e07da00bc007002d0326003813c818f001c1f340bd800e0f9a05dc0070f022c8205bc00703d102d600388328167001c0c540b1800e04ea04fc0070659025600381c2801b001c0064093800e06ea044c007036d021e00381a88103001c0d1407d800e066a03dc00707cd01e6003837480eb001c1884073800e032a037c00702fd01b600381d080cf001c2084065800e1542031c00709a1017600384a680b7001c04f4059800e01d2029c00703a1010600382f4807b001c0b24039800e057201bc0070ebd00d60038652805f001c098402d800e04ba015c007025900a6003833c804b001c132401f800e044200ec00701f5006e0038a16802b001c2a84011800e0192007c5d7000f001c58986771631001e588801f1622006c58a8053001e2c640248b1d07fe001c08e8011162a292c38682a30cfa19ec0a685db008a196444186b50e8605da008cb1916f9001e236805b000e39245888053001e2c6400d8b1500922c7400e8e5f0fda00a400886391af234ac16582c90c9a01442528eaf1db232e458382bd194e1e6c0878797002a044c50a85ff004a22c458b808714722552012c053001e2c6400d8b1500922c7400e800707fe3a6c280832f149634ac3868051024a04cc0ac8b1f012600bc575884d02c20224036401f9636007600d8b15163229cc455867b0bfa19f200dc053001e2c640038051007a02f400d85010039006e029800f00a200f4021829b16322c6c00d88ab033e007c0208228803b137402480bb035e01ec2008bb2802b21dc3cb80da80273abc070400f96222c6433b8db9197234fc014801500262c54695864d059e003c0098b15002a006c58c400f9632001c724805b0c2e00a46bc8d3f05e622245e487970d8a129443b80831db23a6c3228363142a17fc58e83ff0ada34ac58a8ca700a6003c757801d00b6001c72486451d6e193476c8097162e00a409280071c9235e413a83091b1d007658b8025087205ec30e801d1e5218143938193149604cc0628037178d00966148b1e803b001c02984d5044e0ffc3b1807306ed004e00a830d163a014c58c8bb3004a2c7c58b805d0025006e2c38178802b34fc03180071c92016c0148d7905e622245e48797094a21dc76c8b1b1cbe18e43f68569010600b41868e9915960d8c50a85ff002a2bac00d8d2d0c9a056a00dcd3f000e392402d80291af20bcc65c888917921e5c58d86391cbe1fb42b484a510ee020c016830d1db23a645658363142a17fc00a8aeb059e08240218053163213740318ca7024a02f4102807b01a612f427f86570166363200ac007163618e402d8e491cbe1fb474c8acb163a18dc02984dd065e3b640158039002a00a40298b1d0c6e3a6414d800709ba0cbc76c8b1700360ff400e8eaf0da21b6404a806e8037001c02180290536014c26e832f0b9e07cc1ae80f10035005600a88e9006a01bc36c8eaf0da100562d185190052014c58c8007017a010c14d84dd065e3b6475786d10db2185403781450ad610bc00a883b0f6a054c79e40399db2001c58d863900b6392472f87ed159600ac79f8bd10e52051436c8eaf0da100d602180290536014c00a87b4803b014c58e805d00ce00a414d8227003a01c4105856f00f900b602d80071c92397c3f68b1b0c72329c0148ed9162a34ac32682cf15d619b41b18a150bfe292c37c80b519722c5469580070c9a00a41678aeb00b6392472f87ed163618e43368ca71db218dc03c8cb9162a34ac003864d00520b3c575805b1c92397c3f68b1b0c7219b46538ed9016e01a40168f3f16322c6c0038441162a014c21c8035000e0ffc029832f006600e426584b5001e05c41ad4035976a) (ReplayFast.packedGroup 5 0x1d400640179622055c14d8b0b017e086c5ba401580820032005cb110cee2c4c0928d2b001a2c5c6538003162a19340098cb91a7e363c3718d79047619ec33e80531b7209d416280191d3202e400b8f3f0e360bcc16587ad111218b408787c100160cac38180150106037c76c8a150bfe1c94014801b00ce215c0088063012a0ec458d8e5f0c723abc034891917a2017a00ccb11162a004c0068b170cf619f40298005002e2c7c21380290036019c42b80110436018c2ba809511620ec458d83071182247422a8bef06160ba42ca40178082003200ac06b0c51004e00680cd0159003658b80150cee2c4c58e80190026021c03c80bd003e276402c800c80272c4400c80031a7e19dc65c8623105a209c00a864d002e34ac42d879b02d203dc19582751626049401d87031af2363c75786f51d363cfc00e8a4b012a1fdc58d8e5f1db2329c0138db90c12302418b80c315e602bc30d854b00263adc368834f012e1b642ff80d6804319f40448024803b2c7c00c8677002a10540108455003a2c440028b1f084e2c4c04a80c5163616943f583a104b609644f6401d9622008422a8b1f082a001421380190cee00540b48b13163a15d4048801d054621941218095018a2c6c2d2887f0fd601341d082510496148200ec017003a0052010cb11002a005c58e8575012221cc00ec6f50ca219f433d802900ca27444ed865d0e6a1cec017817680332c4400a8169163a15d4048800508ee086c2118079016614cc4c680951635003658883ff0019005e5888b1d0aea024458b816901a9005658b8b11163a2c542ba8091019e0352001cb17000619dc5894003962200540028017163a02440018021162200540018b1f02e6001427d8017163a0ffc04880510566004410d8973003a2554000886f0032028429982790a69008648d8b111636015c58f860b02e613ec03b809100a20acc10d80190c9e16ac21d81c906060eb40ce8099081607b42bd80ab182e2122001cb11002e2c741ff809105660054008801f0436000c45680d30b2202dc02e845700b615bc178866907b2173401883eb046e00765888017163a024448d4017802e010458f4017818a2c4400b8015000a0144008801f003a005400880050c1602ec4aa401d803218ac090804908022c6c456816e80332c440b982b30436193c1be820f013a029c1144017802a00440008954802b00140fa8b110cee2c4c159867b0cfa031400a80b300a6024c58e83ff0241005600b800509f605cc03c8b11082a040c00a844507fe01d458e401780f22c7a00acb1102060c4c2228075002a15bc01e83d9024e03fc239400d9636003400b8b151632)) (q (ReplayFast.packedGroup 4 0x19f4012802d003e00a4008858f0016006c4b28063123a2572005cb11000219dc5898021162e397c0018d3f0eb6003c6bc82f3107e09d46c78007162a34ac16587c70f9208cc195864d024a32e401d87031e523a6c18b80ef1db227fc7578b110042397c007800700062c5432686771626049458b8275197200ec69f8d7905e620fc6c78d2b05961f1c3e48233062e329c25f80af06c63adc00f80110b1e00a43b280211cbe002c79f8007162a1bd476c8a15194e00347618ec5127e1fdc0ff400d962200047948b2f0cee2c4c0928cb90006001c58a864d1a56003c58b82751b1e35e469f89c7016a1b643688db90c35002e00f80110d4a19f2003c6771626002c020800680170c3458e4007963e2c4c1868b1d000e002c33e80ca80172c440028b1b09f20cbc305830d163a006c58b8b7100860a6c008821b0742002c0d58b4716fa0d5c39e819d12ba07844aa81db01cd002e588860b07422c6c1978b170212219c2d589cb013614e41cd81010145001e58f8b1704fe083a000c00d000219f433d80cb00a500060068001000e2c7a000c0cd002a2c5c002842716360034000898d0036045a000cb110026002c58b80171636001400a85a5053608dc00c80110cee2c4c000808501822242000cb11000a2c6c0058b1716e201fc00089548033) (ReplayFast.packedGroup 3 0x2c6433e80010cf601b458e8003012a2c541c14003800619ec1c18b150016001458d867716260024000860b001a2c5c20a8079000d0036588800307062c5437a86771626024448d80c507fe2c6c00083a1046e038c32882d102322c5a005cb1f010e139a003cb1f162e05ac0e28ab68007000401b8b1c80032c4476c800f000e000c58a864d0cee2c4c0928b1704ea32e401d800b1c92003472f87ed1a7e35e4179883f1b1e34ac16587c70f9208cc3cb8b1b0c7215a46dc8ca7061219b41b18a150dae0004794875b06561c0c04789ff0022007c04b860509ce02c475780a8801b001c04a8b148017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008840000004080001800000000000000044020000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008840000004080001800000000000000044020000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008840000004080001800000000000000044020000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 86, 90, 155, 156, 175, 182, 210, 215, 219, 229, 235, 250] 0x400082008840000004080001800000000000000044020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
