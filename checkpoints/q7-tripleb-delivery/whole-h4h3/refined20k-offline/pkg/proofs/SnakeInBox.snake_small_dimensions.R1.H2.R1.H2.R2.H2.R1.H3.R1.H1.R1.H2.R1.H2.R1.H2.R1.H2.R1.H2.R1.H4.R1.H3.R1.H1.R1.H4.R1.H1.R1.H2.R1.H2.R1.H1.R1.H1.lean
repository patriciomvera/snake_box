import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844f899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2b45288d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10e1e9)) (.fork (leaf 0x11518f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459895) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda19431845) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f879) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1111f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6604c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1a232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043e861) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742681d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x10f1d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d89f)) (.fork (leaf 0x103163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca33462845)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x11018f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1101ef)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d452895) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c69857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e434859) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xda19426845)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x10d18f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10d1ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2744680d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043e841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1111d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4778d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10c163) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459833) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043e879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11218f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0x120810))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b43584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043f87d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x103145) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10218428821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x10e18d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762b45582b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7f21d2c91d07490ec63b08b4c875f1c245ef870a87470e8c59f43ad8efa29ba1d4cb4703c208fa1d2c91b03f906e60dc8b4282b3052c0ac820687471ba45ef86e68487090c5a3423f847e2d1a1c5c7c115ee20321c4c91f03f90cd619a8b4a870f087c2e2424984922d1a1c2c585169d0e0e16a82cf03f50dfe56a8abc86fb084c3a587790e850dee1248b9904850dde1e383c304090dd60d98b4286db2b0c5a743658dda2cfa1a6c95d06990d8e4d689a516b50d7e1bb837903f50d364b0820686931bc459f43458b66160219cc58106570dcc1b881fa864b16643f1432396922cfc191841d03f60a2c1854323967e107403d80e486332cfc20e807f01c90c1e1b3836503f50c16480899c86070cec1a0820486033fac7fd4289851238b217fc2891c550bee1448e2885ef0a2471342f585123892114c2291a810bc61148d3e85db08a469e42eb845234ea16cc2291a7109b61368d32859709b469842c984da34ba163c26d1a590b161368d2a84df09bc68a42c384de344a160c26f1a210afe1378d0e857b09bc68642bb8016341215cc27b19690ade13d8cb2856b09ec65842b384f632ba158c265192509ce1398c82855f09cc640427584ea31d213fc27518e508e6632827f0472315a156c27f18a50aa659e88a8854f2cf43234123966e048a046cb3b01190a8e363883e808b2cfc02280e485431c943938b5a853f083433a890d0cd90a7671f8e4105230acc5a542899c4200047114283835e2d0a0a0cb3b04b2050213ecc8b191a09de3408b4484df34241098d0a84db349c69482598ec62d3211acd17170a3462119cd431a8a08c60bd8b42845334d410b8d36820f33dc67a8ccf17023342005c00b19ca33ca005c283020e09ec65b8279195209dc64c8273191208cc118823504b209b4114800b1ff23fdc60c400b8016309a114c229186909b61368c3e84b309646264235846a3172118c23118d908ce1378c7a820f09ec13c826504e609d46658ccd197632d46528ca7193a32546418c7504fa08e41198c5518ae31446228107188509f6632827d18c10a0e13d827904ca33846718ccf19a20a046638cb5194e324c6458b7719190a066688ccf19722df465d427f84fe31041048c4284ff08cc622427d8e022d0213dccab042a32b213cc26504ee325a132c27904f6099411c823318ce31a46308c5518ae31446228105188509ee13a8c7684f309cc642427784ee09d41378c7884ef09cc643427598de000c638427398fa083463f426f846209946354231846a08c462d423584b208d4625425984da096461e426d84da09bc7fb8ff5182d09be0058c2484db08a46194265846208e462c4231846a08c4624423584b208d461d425984b209947fa8ff3182909960058c2284b308a46184239846208cc6234231846a08c461c4235846a08e47f98ff1182508e60058c20846b08a46174233846230dc11982351fde3fb4607423580163072119c229185508c611882331fe23fbc60842338016307a118cc2d04532cec614400b966e306a004c009179e002a113c009179a002a10fc0091796002a10ec0091792002a10cc009177a002a003c009173e002a002c00516d6001a10bc00516d2001a10ac00516ce001a001c00516ca001a000c00116c6000a109c00116c2000a106c00116be000a104c00116ba000a103cb3d16722d5a102cb3b166e2d520fecb39167a2d4a0fdcb3716762d420fcc00b166600220fbc00b166200220f9cb23001507c658e800a83db278400541eb93be002a0eec9dd0015074e4618006837722f400341ab9176001a0d4c8b7000d068e45a8006834322c4003418990f6000a0c1c8790005060643b800282ff21cc005415d8ee6001a0adc76f000d05663b6800682af1dac00341558ed2001a0a9c7410005054639f8002829f1cf4001414d8e76000a0a5c6a1000d04fe34f8006827b1a74003413b8d2e001a09cc695000d04d633480028263199c001412f8cc2001a095c65f000d049632d8006822b196400341138cae001a088c655000d043e3298006821b1884001410b8c3e000a084c61d0005041e30d8002820b18640014103800e18540024101800e184c00240f9800e184400240f1800e183c00240ef8006182c00040eb8006182400040e98006181c00040e18006181400040df8006180c00040dd8006180400040db801217f400540d78bd60022067c5e90011032e2a38008819310ec00440c18872002205dc2c7000902ce1618004814b0b0400240a3857a0012050c2b90009027e1418000813b0a04000409b84fa000204cc2790001025e136800881270554002409182a60012047c14d0009020e0a5800481030454000407382220002038c10b000101be083800080db0414000406b814a0012034c0a30009019e050800480c7027c0024061813a001202fc09b0009017604b800480b701cc000405980e2000202bc06d00010156035800080a701a4000405180ce0002024c0630009010e02f80048067016c002402f80ae0012016c055000900ae0288004805300bc000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa7472542f7896e3962176c4b51ccd0bae17582ed053a3922176c4b71cad0bae25a8e6485930b24175829d1c8d0bae25b8e54859312d473142c7858e0b2414e8e44859312dc72942c7896a3982144c289058e135470842c78972387a15fc2ff057e135470742bf89723872159c2fb0566135470642b38972386a157c2f7055e135470542af89723862156c2ad05da09d468f82c8855b08cc6a5427f84fe0bac16382bf1a3909fe1198d4884fb0acc255827d055e09fc15684ba8b631d645a245af8e9e1ee429d4339969e16cc19c44a78002129a23ac4cf168d05160a28b4e827b084c09e4471946228cc23a847087e7083403d835b00e90fa610683e8801300241f945a985562d2a14fc6cd0f660a7a2d3cb3f0dd62f641a4458b93322f944d04245968e11245c782448b0b2d3c2c58b990b0904e609c8b40814f085405345898b122d3a2c0c581169d16962c58b4e8b3f1f9c5a2459b8fca2d122ccc00710e9164e000887e843b0874558458f945a2d322c3ca271699160e10f8b148adb28945a6455594562d322a8c2270bcd153e3748b3e8a9b1bac59f454b90762d1a2a4c837168d023621d808c850b000414245478432279a08bc213022d110610c84408a7f085c3ba453d841a01d2071c0e3167d03b60768b3e81cb039459f40e781ce2cfa185c30b169100c61048030836b06d45a1430986122d22166c005059906c60d88b4280cb000c032453b84261d0a138c00704e10cbe1978b4a86270c4c5a4431186222d22186c30d169114e61138b1e866f0cdc5a5432d865a2d2a29bcac3169d14ce0048b288a632aec5a7452f907a2d1a296c7e3168914a65628b4e8a4f2af45a745158b062d3a123c247168d0dee1bd8b468a231c3c5a0450f841a19b2284c7131681141e3848b408a071c445a044fb8e1a2d0227ac839168d0b0641a8b46856b00242f6427585820ad467f8d01020e2d046728ce919aa09d422accb90d9632ea15acce505690ba677184551dc90b8e17182e903f513ce59f88470cfe0d920bacb4302ea04dc14144f1968604cc0de81b8897712ec63142b5856a33b2257c4af1f7d13be2578fbc84fb09f464744ab8956327a274cb49007e012418644e7968a207c3f344e59f322a5c7cd44e39d260d0c74a44e19b92208c6e544dd9dc6258c77244db93a22d0226ccb490616029418644d791a60b944cc44d59c0e130470244d39bae37245cd8dca861f0c3c5a444d193622d24169830a899f1b1c41a406f96920c4c5b7830e80db01bc0368282899b0a641cb44cb86aa101c1cf41b7836e2d0a264cacf15962d6a263c3631339131629a81650a01130e3bc878103f913064388b40897f2d1c128844884832d1c1288241097b07a40f381fa86a31a44384433386662d2a15dc7830f0a07f215bc2090c490ac65a287eb17d61f9a140cb4515a609ee3a787e284f3020404e81fa84df1d7c40e881084db243448481fc84cb0f141e08b58846b3a4c1a88e948453266c6038996801708d425e822904da09cc692826f056e0ac4005826504f209ec6828d0705020aec65d8cb919ee33d46458c8d017e1b4459f42bb9926329c15d8cbb19ee327437a8b40857732d46518cb3199233746728cee85630ac466182bb020e336215bc2bb020e0adc66e8cf10016341a25ec2331a9d08d66b08d5f097a08d46a844bd84e6348416582f1058708cc6a64273858612f415a8cf104e60adc66f44bd9a060ad46728cec856b09cc66d8cd9050209d611c8cbe84e708e41588cc484730ad425e84bf04e609d425d8238897f09f464844bd8956328225dcb4b168631840278c5e8973384c0038e14896f39340028e4e896b396c4698e5c89673c742088f1e89632d247c785251f2112be7dd848d1f7112b67ed82271fb90ae67f180091fc90ade1588cc9057212ac13c8ca485630adc256827d056112b62558ca284fb322c646827d00fe2cfa119cd4304662d1c3c38d448957326c21d8c9c83670d5c145839e835f2d0c0d7808f036512a65a78ad30f5a2b0a253c2ab05c60a12252c00105ae0a3414244a38cf21fb2250c7e91689127e4fd8bff13f912763f08b44892f022410244938b0e2d3a248cb4f15ea2aea051c3b301460ee2247c16f0a26065a118c2310efe2d1a246cae51689122e5a0870d0276121e38b8206890b14142878b5883e31bbc59f417f83da05fc0f88b5a890702a405681fa8903118422f81fa88ff2d2c208833682772d04386813b0e1111e6181830c88eb1cd439b8b5a88e328dc5198a31146a081c397873116b511be7b78a391ee111a60b0837a828b0d640a2445d92421b344cb445b8f3a1e645ad4459811e08121c4c9210711115e5a388690f8220ea22ac96b12ce081a227cb8703690cc61988b4a889b35f46c9444984822d1a09ec74d0e8504e609c813d0e1d111e7d1821d1f4911165ca824088872d1c13183a8887f3b8c1e48ee4887b0d642c3443b8d262d0221cceb71d9510d679582191e59108e7e28422885f2edc2c44427968e1aec41d43db87b63f3a211c3db1f99104e5198a3116b5104621a8b4a87f71abc37543f995e22b9c5ad43f594522d321f9caf110da2ca21f7c77d14dd0fa6354866c828b165c2c24095828202542a2814487c71aec4ce43df87362e941ce43dd968614d41ba43db9f92087c7e543af875e2d021dfc7c90f8e) (ReplayFast.packedGroup 6 0x1cd657b8ac68e6310444e883bc835306a42aa44e7968a19bc273472f88161002396c6c10d8a07f21bec1fd0ec20df2395caf9160a1692393c5110222141a13bc2770cfe0e72392cbd70a991c4e38c871b16b51c465a087150d0e14421f4c68b07d119965a2881d0cc91c3e5a2881d0eaa128220fc41f16910ebe01c8030810f2d0434883ae80ef021c03b41a9835215b2359cec91db61aca386c69110310d1e1a382048d7b2d1c13186bc8e17220c2c941d19aee07446bc459d8a3a16742a847099d8609fe76b8eec84731a2c40641078472041c13f470795a62d12382c07d0c691c0610286fb80fa0e7237bce9d0deb39cc74346f19aee1e5c6bc46ef82c21ba2376c07d078e0f7a375cd77038a35e21eccee307b23b92374c2050c6a00ec34046e79e9e3d8a372c2c305e11b866d08da882ab204c0aa880c8dbf0b9c17081fa8db72d1c128816104851ace30286190c0e3c1430482fb0d651b5640d86d48d13207434446d799ee33d407a80fb0409056e0ad84a08dab20845ad46d39db63bc203bc0770a791b467788f048d9f38bc14d8e308d7b05e411f4651809a194235bc4c314d11ace3068f430d4e1aae7a986a99ece3de21f0c3e104091a9e30a85c507b61734161842305e11a9640f82068d47099c5ac46a19b5236f234fc6710a1d055e0ae815710291a7628684c48d371a342874699967e19fc42b854e849f2d1c127825f06f51a5e3488b01101904fe296813f094102be59f87150cf20d92055c0ab015e07ea34ac9a91372104a349cb490a26010418546898ebe20520e6c1e103991a060cb8b83033919f614b83c3073d03fe26c8635032d03f607f80fd16b105ae0b581fa8cef2cfc238865b0c62169a336c687104a203a335c30d17460c4209ec777027919a659f867b0e2a0d92333c755040d06ee4fe81bb13ed19963aa859a8cc72114330c77d107d197e343881f0cbb205c5f68812839b02c431441c7838e07341bb465b946a28dc103465984ee2cfa227cb43089e0dd232bc77d14fa29ca32acaf71699194e14582848ca300d405781630061193e090819a8c9b07940f181fa8c932d2401c86328c8f0a3c14246458982098c160464190ca21042a5463f837a07041bb463d82c2059c160463b84a2096c2a54639826e045a31bc1931716065231ac1bd03820812319cb4905321484185462f88a618b62cb858c8c53098c12881610495189601f81c1033105f601b817d0061188e35f850e8c431eb45a2461f91a2265a30ec41f1691186e4d889af16922cfc28980410619186621f8ef08c2f0d0c5a440ed967e03b45ba80e689573dcc25545e39e963d922f0cf4b1ebd0bde79e8f1305ed170e7748efc8b830abc76c45bf9d7e3b622decebf1da516ee74c8eae853b0a7474145b99cde3a0a25cce6f1d1112d625c84b48b6f373c6f245b59b9e37aa2a2c2c51b7113566d28db8896f36946df42bd857a364a0efc1df1add12c66aa8d6e85eb077c6b442c79aaa35a2157c2af0b863b02157c2af0b823ac2157c2af09aa3a6a157c29d096e3a1214ec29d055e0b1c17a8e36853b0a7473842af895e0abc2df8dfc895f12b42de8de6895b0b642dd8dd085b30b142dc8dba858b0b142db8da6858b0af42da8d94857b08cc16c8d7e8467077c1628d6a83bf0af41198d5680eb0834054807b03be01d221bcb17113109ae58b89c6829309ac0a440bd886e02f2094c5450251050e2f18142847308e42f0427f847233a413f84b119f90af611c82bd095a33aa223c447095d17262e484ae8bab111c2ea46158b921752309cf6d1efd18467b58f7e8c1f3db47be460d9ed63df2305cf451eb118267a28f568c0f3c2417f46059dc23bda301cedf1ded18067708ef48bff3b7c77a45fd9d6e3b322fdceb91d9517e67478ea48bef3a4475245f59d223a9a2f9c2ed1cf50a266f882888be337cc14445ef9b8e376a2f6cdc51bb517ae6e38ddc8bd3366c6d845e79b3a36ca005c00b1b1517960058d888bc333a415e42398bc208e466045e1997a335a15ccfd305710bc67e882b885973f4c7eb42c39fa23f5a139c2731ae50ab61398d70801709cc0058d7484eb0ab46ac42738bc20b0c17882cb04ea09cc69145e1855a35722ebc2ad1ab50ae67ea82b887b73f1c1ed44af9f6e12ba2eacfb5095d13be7d984ee8b9b3ec427744479f1a111a2e4cf8b088d12ee7c484ba8b8b3e1c25d44ab9f0a12aa259cf8309550bfe78d82fe85f73c6417d44359e2e10d42598f24886b10d479945c39d5a170674b84d59d0212de14e8e6c85db38f417642eb9c760baa164ce39059112d671a82c6853b0bd425a84b71c660a7472144b7896e394225ac4b51cbd0a267018288857f380415f42b39bfe0aca25ccdfb055d0bd62df82f5097237e426a8e08897312e470b45bf9bc616f66e685bb9b6e16e66d185b79b2216d66bd82d99ace0b161198d52857b33ec13f4233896208cc16c82c51a3633e415e42338466351a258cce7095b32f4669427d98a209f2180cc4f04f90ae618082b9095a3f8215cc2b91fd10c0618084b1095a3f7a258c2b91fcd111e2238fa109623e5a223c4471f5512ee25d8f9f09623e5225dc4471f5112ae2558f9d09623e4a255c4471f4d0bfe17f84b31e510bfe21a8f3685f70bec2598f2685f710d479a42f785ee12cc79142f7886a3cc2176c2ed05ee))) (q (ReplayFast.packedGroup 6 0x1612367cad313ed182e4688a688c1310441d982ab169504be5a08ce508aa041a08ac12f022a140a303c6070c150bfe17f860a85930bfc30442b385660b22156c2ad1b0909ce1398d868c171e5c30544358f2e3d52176c4351dd23c0a175c2eb0d9e0bb473e48c185d639e23ccc2eb1ced10d621a879885f73c1c17d485f816a23022a1c54316851ac63588b408d971b2c5a0425b968a217c12d8b3e8d931b245a048bf81e222fa443c89f110d1b0648086750d81200e482880291c310b45a546418d5a219438c84fa839b17740e646238c822d1a0bec7b30cea188a077c2df02f903a607780e890972464360468590962d1a337c7ab0cde1a14287459d88361672341c7b30d0619bc311466b8cd62d2244bc29b1672225a258c5d70961237e260886906f523764d786af133922b63d588ac91b7104c238885306c9236646888cf03f9235e57a852891ab18c432d40cb81962d62466c7b50a4d232e5a784810a2923265a785db0a29231e78282fa918b013401848c38a461542460c0b703f522fe32d875513f122f63a7853a91772d3451a88a10b0d22e648188a30b8522de3b38312916b2d3c2ee849291672b8429c480395aa1eb440148b181d207f2457c45108a607ea316c62d0c5e11440fd449d968a127429648ad8cea2142074c0e901be1ea41be4305935e0c12454c6070c110d3e2378b4c86970d2c1a78b58914f08cc15e844d0dd6358a027c04f16852296776889d8f323c0421a489b85a62d2244ccb3f06ca2f440f848958efa21343b5883e912721a441f488f8c3a26bc1ca829916911dae3df87bd03f90086010801f0dae2cfc3ba8b408e7f3d1c7a78f690c2618541ed873f084617343b585c4911b21a45a0488995ba14e2368c6d105f50d3e749834f1d29221e44285928b87222c2c9434b9d2a3a4c1a58b4a869f0d3c5a542f78b860bda441cb47119e234444081fd0f7a1522440c8cf057516265a7851517721622405cb4302f2202a43fc78314cd21f64d789a290f706745b8819a90f321640fe88cf132d1a3e3d5868f0d3d1f263e48cbb0f3921de35a86710f56214243ac75714fa27da24ecbf3093921ce05d820490e336d42708dbd1ba521862e286ab8f2e1aaa42dc9a117c2265a42cc915123207f2428c9190d1e143a3b9cad30ee5134e6ec84d31b6a36f2425c24716f608fa41ecb4d1077196c2aa483996960ccc5d38330906f07ec2418030906b242c414c9af1331209e1288196904b2d241878ba1061913365a4850b08f1076e30e89af099a2d220ecc1d903b62d6220cc41916b113a626c84e90409206630e899c901f1e5c7a9480b8a6a0a0a404c2930409201e5d0839a852f0a5c3f7480395f22b1a3f9c3b9174e0eda14dc29b1691047e08e811f13f11fbe1cf8b7507311fae434880c8fd3211c5a24659908e19fc2a7407f80fe19623f3c5130fad1f964fc8be913fd1f8e3e08af7158d1f864bb865b00060f4c10247db8f6a2d123ebc041032911e65a482d308f11f4645185928f9f2b4c563461f9692107434943bf932e187c46783be8f9b2bd456347cb908a212c0cb47c98d962d02360c6c10d351f0e57b853080c7039403180e6868b2d3c0f083448e5f0d54058842d0e5d121e38a84868f6f065404881968f5f2d0427d8bdb0a051e965a482930625013e0278b4a8f472cfc35883648f4300e40b681948f3b3394083479b96920c245d783108e830e545da83968d671b1c4cb44e5842e081a13ac4e51aca2d0c6a886eb04ea35b46c0430186021d0479c86b28d4f0c0435345c986021722303c7410c0d0bde79c874105ed12ae18084aa89670c0425944358e8210d22ebc4e50bad12d636784b485931b3c16442eb8d9e0baa2f9c6cf0be50ab627282ac84fb139413a41df84fa13940ef427389ca09ca157c27d0d9e13941578ed2853b09f427286cf05391516272827d0a890b66272827d05b10bd613e84e505e912be272827d095d12b613e84e5095a379215ec4e504fa0af2119c4e504fa08ca083c4e504fa041a162c4e504fa0b146df45e9801617a22f3c00b0bcd170627286cf04fa170230ac3010c29111e18084468bab0c042ea44bb860212ea2e2c3010b89182e79c860a8c133ce430442fb8e820bea17fc7411e160bfa3cccf391e811e5e79c8f428f1b0654019819a8f1705cc0bb81fa84932d1c1238b7f04911e2629081950082011c1d147879b3e36a23bfca7514f22d6a3bccb450f4e207c15847779222244c0fe43df879a02cc10243d586aa0ddc1ef43cd879a0f545ac42dd96920d0401e831085af0b5c16e81fa8eeb33dc38e8cf48e133aec21f87088ee7196c4fe4771911628023b7cb4702f21db613182468ed73de47bd846f1eba3d8a3b4c27d09ca359415e4767867a0cfc5ac46278c86189c15b47659cfe2d2c7508ea30ec7138c7438e691ce51d6e74e8e9f09c639a42dc475987b61734211873e8ea7203c5f9880c847321a43df82388ea31ebc5a2474d903e1a1c408474b94722d323a2c41106591d0e4228b448bcb222c4fb400b89ca179400586eb1ac5002e156800a89cb345c2d88d18860313945a6427d96920c04023827c8d9f1b3c5a447419e1e3c3420f473f9fb20ae239ec6c10d16143a39dcb4f15ee0db239cc41708422d62327c1bd0c9d1bb630e840b0b1519f6376867d04091cde21d8691076d) (q (ReplayFast.packedGroup 6 0x1cd253dc36b081e02c42004a7786c6268a0bec68d02f929b62718e6894d716e42dd4a5b8f521eac0fe48cd969e2b544664097847e025c224470b913e1c2a330c7c10cc12946068830a949f13043424a4d8eae127249fcb430a6a2d2a0e9cae31122074c49f4a4b8d5e2d024ebc34100c903265a480470191251e092836484f719fc571827a8def39fc5a58b491cd6138c37b41d383a627fa2e6c44709de1732482c3d9040a0f4e77183d31dc91d6e48289468ce739fc5a58e751d0e1d6a299c9d70a65073e7bc8f63039e1d621f4c67307d1290644889c6947723644e889a293c70854103492994760d9212ec929168d09365a3824d04ba091a14ec29d0b7525865a68a4103f924a6126825f048d0c863d583e880632d2401c803106420c3a3cec43f05ed1b963fc87f70ad917361ed84230dc90d1e5a68f5b1ec60d1a065c5cd08450326185830f0192032a2fdc90113a2237222ac4550f39179e49485e70bf524ae2f38960914f278c22a88a691db179c49488ec8e7f179c39f476993c611543b443018bce0c02353c5e70d4d16ee49485ba8bfb24a42fe4439925210e20efc45503bd0abe494845513c624ac157429d88aa278c14e454588aa278c2a242d988aa278c16c42f588aa0bd2257c45513c612ba256c45513c612b215ec45513c60af2119c4550465041e22a8106889b278c22642c593c6115416245e993c617a2005c9e30016366c6d945c19252278c22a892b0b810f6e2f383da8847179c2114a4992523aca523c9e31b3129164f18d96948724a475a4a418ec215b245bcb4f0b4a2e5c28a4405880a22da352c81d0d4928fe4d78a3d8d76266251dc41f0615045e08e8116945f1aec41f47598bce17543ac4a2d8082038a515c5b113f128a66ea8da109a9289e1ac8940944b29f43be8a68944725940cb47d79692259453e87d6943f2b4c5a246cf8e9e1b3a50dc9e308aa0bd4375844c942b13542dac5b50565284e0208a08942325945344a0f969e2b4c4664a0d975a0c221dac41113a20ed2143cb49040a0c0c1438310941304744fac521032927ce53e8a6e93df21a44f6c7a70cc50ad621982b48fb32d2429083088bcf2d347e08b031f85134e4f18d990bcd07266e184d282bb071c0e4826482b705740ad41598fb213cc2a7812502b1279e0b38b428b3f14b40ac859e93cb047431c49e39b1a1d446c749e1969e165c1b0851493bf2d3c1b585b31341185e74986171d2926865a789a10b01010e021820492e73d8c776897293ab14944ea49dd807e0d0441249db853222bc012830a93b3203c7b349d58a42271e51a89fe82d705c40b544cd8b6e12d21adcb49040a00f4266407581160d6c03a49c38b7a0bda4e0ca350fc926fe1dd8b7907790e861bb8359074126f6090819893772d2c29a82d3065926de22a8b4119ca1dd411949b58f3a115622a8b40929336ac6de8948887b16cc21e49b384da162a4d8c7991d1526ae4638860934f022c1d949a19786124a4cfc7b10f6607f2464cb470ea223224c9c69112b1261642f8983885a1aaa4bec7830a7525c61fa8c010aa910360f883651132011c12d8194880b101420644e587a625c427249798566374c6f44973913a3d3a49fc9af127d25be26a85b7096a12e4475496d872e019c1cf493f8cfe24fa159c92b056512d649584b4857f24ac15f45f1925617c2144c92b05110a76495829c8e272b24389496b840a0ddc149839c92d31d54243496781120eda272c4e5040925962928b4892c7023c041819a92c33d6c5a684351ece184c353846f1ef11c161cf839b05261c124afc5910b2a249a4aec5950aa11af65a385db0d79256e208873100c221ca4abc20f04160a0a4a9c05700b60eca030c3bd00c20eca355c40706aa10022fdce731d1a253c2fa8eb50bf63b1c2ff8edb11523bc430688c70d561a9a4a7ce8d0ec90dfe5a7890b06fd25365a789170a61252e3568847107d1b866eb84d309c21b823b7cad316891af65a3876f16f61af23cfcd770f3e35e24a4cdd51b3e13521a3c46f1ee908d67498e95046a0d1a4a3cad10f991a4e30e8692928704bc16347bb91a2250a3dcc7b90f7607f220cc425083125163b0853a8e6b1eb439a49438d8a23ba275c54309d629ba4a0c35d0a6124ce24685970a6d23c659f88f117a219a2498caed10422042495cdf704b637d2139c2731aca35b2494ceab06ba3aa22a1c54316951ca63918729040d155e24685570a6d00ae015819c8d871a44393406980fa038c034839c8d7f1afc36181fc924f070c0df8b58924b29c45f88a66924712f44578116923b35442588d811b061bac6b182c6888b2d1c0588251168e1114121482984da20a248dcafd0a65244e57b87ad15a62b1a47fc6cb0712265a47ec8690d5a1442330c8690d5a198247dc2bb10d223e6356883e91ef3bb477784dd1d9e16f247ac07f069123ce5a0869111e611c420989cd0f5d23ce5a088670e321422206c40d16b123c659f867b0e2a07c20e7cf75097507260e481cf06ed23be48b89d1132d23b621f8ebb09723a8c75a8ec71db63bc4463880f1ece3de42ea83db0dca108c2e684bb1eea3d8c7a7889d0e123acc475ce9d09c62d2a474c05303b5239e43482c08d6f29f435b45ef95b2160a2f5c5ef0bd637246e58dc1173636d2472c941128a265a471c5db090216023cbc8af0b2e) (ReplayFast.packedGroup 6 0x39ac6a8827d04e6134c5238d9f1b5a17ac6f082890be62d3c5a381e11b6a37046eb8ded057e1e645a2891d148a36a44388de9056639cc74685f5129e290c2fe8ef917323ebc5a48ecf1f022d2c73f86f709c629247648edb0c0a186446382ff1256227454285bb0b7212d42db8ae509a9035e1958a9a819f00c47678de1168a367c5a78b4703c236d45cc81e703d23ebc5a4812f123a29146d488711bd20acc06782d7168a367c6f08faf1b6a04bc48e8a451b5221c46f482b3019e39ac6a8827d04e6134c5238dad0bd60a242f984e11b82375c6f682bf0f3239cc74685f5129e290c2fe8b45168233947a38faf169e37845a38b491b3e2d2c2168a7b163d033e7358d5104fa09cc2698a471b5a17ac14485f309c237046eb8ded057e1e647398e8d0bea253c52185fd169a11bc7a38b491eb63e0477c830114922b944b740c9969e02d405b88af13c1025e4a3854e806300c45a38b4f0bba025c4f08031168e2d3c2ee809706d60d145a08d9f168a2c445a6846f1e8e3d6c7c08b1280632d045a480c90a42025c4f38b4f168e00c406480970a8626bc2c58b4d10a62c0c0a24031967e010412886811412033c4f38b4711a600c40378b4b16320c6c1b88284819f162c30e8317169500c62e580cf13ce2d24469806f16960c6c18f833d067600c45a1832b1515032677c8faf1bc22d142708d9f04ea291422a8da91521025e5a089e71f5e2d3c7358d5104fa09cc2698a471b3e36b42f58de1051217cc5a38b4509c23b3c04b80c90bba277c2228ce5025e3d1c59f8ccf123a1dd452288a71b5212dc0e48dd31bda37a415f82b30f3239cc4a78e8d148617d42fe8b1e81933ebc5a38b490a8603244f3847d10022c6c59f40c9968a367c13a8a451b523be46f084e108aa2a4204bc9e7169e2d1c5a28b49162e14845e1845108a6053c1b585dd10be22d458a80970892035c2d08b3f04b6094c33f80c905a22d2a0a7cb49168a2d1c5a6852113ce2b8c23e8b1b167e237433f89af0d5e0c842c5840d11b2296437f87150e2e1be40a7815102a6196c40b8b1d14012c5e6f08b451b3e36d44f38faf169e2d1c7ad8b4d1f023d1c2378b110bba26d448e8a451b5221c46f482b3162d2c7e59f8775169a11bc66784e11cd62d247ad8d511f022d2c73f86f709c629247648edb0c0a1864164860d0d4e3de47b3880f05f62a142dd85b9096a16dc558cb431aca1bac16c4a919cd6354413e8273148e36b40e48ded057e1e6426985eb051217cc5a48f81169639fc27185f91d162b9475084b71486374c2fe8a9115612b966a88b431aca1bac5724801968a2b8c33f89af0642162c42988d910021fec0a7859a81932cfc4d780c907452c7644886a4963709444fa4b19968e120c25f4853968a2b8c5a688dd0cfe274c4e5832111b2053c0a8849d0aaa214c42e8412962f39ac6a8827d04e6134c5238d9f1b5a17ac6f082890be62d142708dc11bae37b415f87991ce63a342fa894f148617f458a8ccf167e1dd45a48ecf169639fc37b84e314923b2476d86050c320b2430686a71ef23d9c40782fb150a16ec2dc84b50b6e135467288a6962b2d1c05884be96272d3c5a385dd1cd637842708d5104fa09cc5238dad1b6a37046eb8ded057e1e647d784d30bd60a242f98b491d9e2d2c73f842d09c60b442fc8e8b14f63a8459f8ccf14861dd44da85fd123a29146d488711bd20acc37b8a491d923b6c3028619059218343538f791ece203c17d8a850b7616e425a85b709aa33944534b119cd637842708d5104fa09cc5238dad1b6a37046eb8ded057e1e647d784d30bd60a242f98f811df209d45228da910e237a41598e73129e3a3452185f50bfa2ac437b8a4887af3a1c57543cf9dc63b941e783d716b127d602089f4961f37b415f4b0d8b162d2c585c61d062d2c263d388470a952c1e15d8a6e960b0184439c04910e52bfe6c08a44862f0c5c1854031815a00c2579c96514dd2bc619d87a4934f0dcc4d34aef8cea1eaa575ce9d14912ba6020882695cf085c3944317862e0c22150c2a10cb52b96163844c80d7017c03587f2951718d4545892680632d2416a803095c301045a447ab8f561cf20eccee31dca24141eb83cf03b10b3619d82cc87d31efc1f4453f8ebe28dc3aa881d0a7d2b6e4b2849e95af11346d54acf8c6a06e2565cb4119ca1dd41624ac5889a1352561c377092d13967718ee507b21392558cf5b169a3d1c2378ab0958312cc55fc4ef084525de73a8e8689cb25dc2724abd89aa133255dce9d156f292476146738ce629221fcc3f9158d2ace5a582a506760cd2256cdb5199e2cfc5a08ce5154a1dd425685b709c23682548cde9152128a66d58db510e236f45144ab19d9e3b245514497877a0ee41528496955f37a41594aad840a0c0c1664aab889a36ac6de4aa985560eca553cb49007e0d041874aa5999e2cfc5a08ce50eea1512551cedb0c0a18644548aa1918e18344078a9f9ece2a767bc85c50eb12a365468b4895370aac142440596920b442024a9996920b440188039152f0fac1854a9185662a3e37b8a48951b0c4c5b883109517168403044af895e12d2544c2c905f61aa6306880f0d521a9a3a5cf6f0e963dc2543c75713f92a167628ed7087e3bb212bc257032d2a0e5ad821f124d2a063b088bc8e8f1d1c3ae897c94ff078c4f2473595aa)))) (q (q (ReplayFast.packedGroup 6 0x291a15fcdef057d22ce6c18a44915b2c0c5a648a793b62d22446c2d11309200e4e8895a86030c045a746bf8d7e2d1a3cbc797169d1fae4718b4e8f7b2c245a3444988922d1a3d4cb09168d1b464ee8b48887b10f45a746cd91fa2d02080c101117d18264e8860883df1d440f746b995222d1a347c90d15dd19d62298674864319c4190466992e22d32275c96509d519063208b40827b1ef43b0813c824716c409142a7809e0a9a154c29105511966407873e8b6f3bc47768a888a8f1d8422a44dd99ee33d445386d689a702c4446854a895b052c40944558d221faa18bc4710a8e104a0a6c25b04a21522064cb490a862d2c0a6804108aa103c18b896514e226545a28b4d169205340208b4b08aa103c18b8965019200c42a184ad14e111560a680c9169a00c426986cd0a8616dc3668b490082220420e845489a72d2c5a4814d008213742698b448b6f299c45c82ba89e31c9c32d44dd8a8616da269cb4d019200c4256c8ad1102033c46c414d967e032435d8b45006203245a68543029a2cfc45c868f0576299a0a6c14d16890926427884308250536124814c860b22a47788aa084932cfc06488470cfe2d240188995130e233c2a78047049222b415d4249880e11520a6cb3f019200c451f86bb060a2d144e789c9167e1aec4d78b4d0a8619fc45988d1119e267c5a6897104920a7c46c8881029a2512124c95104910de61bc84ac896b1e9c41f44ad86be22bc33a43639ba616d216bcedd0da109264aa858e835b196459f40c9969a03245a7803115ea2d1456a852881930d8c5a48b47168605845a680310a8617740648251039a02c40208b1506f62d040f381e9168a13040d381ad16021a4416b8753104e20dc3b08965000229bc4e8872d15de24c20e9c3fd152d03261b18b470bba2d0c0b08b4d0192098c0f0844304922d045a2825b03a511562a18a67156e234c18541d3967e19fc3588b49135e0ff41f587a30cd20e8c38b80470616259429081d3090e196c22a40c981922d12159cb410d222d3458087110a221c9c32d89710b1e1d7c4508486819303241b18b470bba2d2c5a482d11305032601884dd1cd637846a8827d04e6134c5238ccf136a24745228daf0bd60a242f98db51b821b846f682bf0f320d8c5a38801145237a41598e731d1a17d44a78a430bfa2d245a186eb1682359425684b5097223ac5248ec90c022cfc3ba8ce5016e02d427085dd10060ff41fb83eb151a13c445780c9097a129418d8b4a89e336d426e8f8116963d1c7d78e6b16921bac6f084e31cfe05447628edd1de20b2435482fb1dda367c2e04363969a00c45868b490d7201045a3825116860d8c131816100620dec5a086cb13a22d2c4ce82290c3a234c18b831112ca14845a28b4916e6150c5718b4113a22d34456869111b213c43b087a90e9e0c0c4b889f7042a196c49b8b0b0e4d2c365a78af50a522b545a24b0b8fea166a35cc031167e17ec5a046b58d6a1ae40fe436380620d8c4018b4492631d4c2838761021a07f21b1cb4f16862c2c0188b41168e09445a28691169a2c045a3816115de0d8c36588df0ea61d8439688d911710d8e577869113a22d345808543133a265c46c87610f5225c43a98931146221bc4338362961700c459f85fb16812c162cb858895cf17fc76d88a91de2236e46386a99eb62d347a3846f0d51113622684b691672cfc46d8a7910ba22ca46dc8db167d17362e284b30b9928ee4d786af1475108e2e28422956f25942754a9f859e2a6a13fc27f05f506660cd8b6d033109d613a8a44953b24745224a999d3e2922548c6ad10d22c22222c5dd088905a6128816914252a0636688d894ff13846e94a7b960a0ef237bc6f7156d13be67b8cf515ce1b5a211c44709660f6c27782cb08460ae24f2cb49008210942918316832716c40c946bf8f4e1afa473c15f13c91afe35f88e693c3197c344820693bf2c0c57b896f969e0dac4d0494795c6214a453c0050e51214e340819d0b6227da40bc03f0fb120066678b3f1aa22d046728775114d1b6e18d8a8c8ceb057c53f46678cce127a2ddc8c7113a0bfc21a860d153d16de538899912ca2c2a267c039061d11563aa849e82b33d9c309846f153900c65a68b450e6a00c45a5414580aa0392018cb4902b22cfc0a2840f0082150c18b896514de05645a48b3f028a103c2a1803100820c5c4b28a71168a220433a87ab1681112643484ce84af06fc12b440d886a3d9a0a2c145006205645a48b3f00822d143c1840d1681111621682d114f510362a18aef11b229c44b28b0c82b32d1433f8031108e2d3c3d38b4d15c60ac424e8159168a00c4423867f15c612743a78b4f081a177442387a70d76152c4348b4082b311140ac88470f4e1aec2a58869168105665a586bb135e2b8c33f8847169210b41688a7b02b2153c4488407008e275418b4445968a211c33f8ae3093a1d3c51f88d907d22d02206ca3f11b20fa45a04031969a2d1439a803082db02c402086db034e209a0a7cb4905a2053c0b680d6860322bc4f0428583c210f206bc1e903ce12f445780d682a71d7c3944031806205165a28b4d019e150c5a08aef11b2299a067c7a9150100c65a78b470062033c0a289e7029e2d2a0a8ce6b16922d2c73f84e314d5053e5a481e703d20b5c1b58521153212f44578a9a828b2d142708031025e) (q (ReplayFast.packedGroup 6 0x1e0c3c28b4d11370e2448946938d26226a26bcb410bb6135c48f8b470f6a248415d844896a304cc0db44d78bb62d1c3da85d916a226645a98b511696135c30f4b53967e29944b74b518bb62d1c3638b40967b2b4c563419b8b621d5c0cd47cd95a6245c3e64b3b968e2104431854a884721a43a943479686059429a8b2282b73d6c7a88f63068e3dec211413f827e056c1034b39975a0cba1c9c38d0726038a59bc1fb166b0a2c1c18a9a894f117c2534b33967e01f420b80f301c5019e033805d077126ce46c89b288d32d1c1288468966307ec1c18b2f8f16231258acb4302c22c52403c807073122662eb8b431aca35b444c4b2d9b52370c3704a2d967e09445164a4d968a215c52649f3967e19fc4d78364846308c44f94b2b967e2d24020806301fd2ca64da85d71ada2bfc6d582c514fe2d12593cf790eb317143ac4a3f9e8e28fa287c7b30a1d2c9653e8a6895430b6455045b78bfa3b142db463d969e0e2429345b7917e18042db41d18f4e18f20e5cd771af22d0c0e881ca8f872d3c3e087c287cb1f04298439587320d741cc8395111e0f944cc40438d021edc021494d969e2bd44a6473b86ee1fba310c44b169e18845a68b4515a61cea591c1c10096113a4dec3770c7e26f2444c9ad11112c8636384b492b313044ac4b1f963e2d0225ac86909692c7e5a286c713dd0da636389ee85c30da41704a439216290a58ec4390bfd1416282833f00dd2c26216836b16112c5e0998204962b249c0db4b1384d22a2a351c25f0d452c463b3848506250dfe5a787b506fd195e46c865695ab2d3c3da8ad50a4d2c3627d813b054123e642688f88397072c1024b0b94fa27da182ce73129e3a3445f85f51db617f43028304823712445a64013823604b40094b098156103c200475b8f6a1d6a4acc259050522663758afe8cf719dc238867b11310d36348834d11422c044ac4b0391b2268a199c48d13ed029605080a506652bbe2d58b588cb33b147a38a851dae227477988c705921962150ca3114660a82545c5ab056927c6027850693cb022c3f94549908a267c2a444c58a2613121a8c86906a1273e0258341107127262168400931f367c6d489c9168914be2a48be30a5d25be42386bb0a9124c64e78b44903f374c15f454792ca29c2251c1bd14f50fd640f84a282db163c5f683f481af2c042a340c981ae24fc48080c881af24fc0b6854301ae00c44988965121a22045374931927e05b44b2854314e10c6e15d80cf03f9064e4168a6682db150c06b816d03262d1459f87a71212243415d8abd10d22d020c9c93f16862d2c5a68541126205b4487854301ae2404484890d0576299c5a489e511a6234446c898f008201bc3b58945029a0c7c19e831b0676064a356c6ad0f51064e545819292932d343b0855492632d145a78ad50a86035c5a6879d969e1f0457b85368b77033c46c8a6689f3006c00c801d0dd1126675085fc880b2a94157c4cd09c22d12121c2af0f3905b649f80c8825f2d142a2816c81af2d2406b8b471262242c5a785dd1bc22d142708db51aa209f41398d9f1b5a37046eb8b0f16861bac06b89311aca35b457f8da910e22abc460812f15ca0b2c73a894f001617b41758e8d0bea17f427c8ef912163ebc4808ecf1f022d347ad846f0352238c0a88edb150a181430c85ba82db1384266414f837a21ea06bcb491bc22d0c3758d51136a12c457f8db504fa09cc6d78dc10dc22c3c5778ae512922abc46082cb1cea253c00585eb05d63a342fa85fd168a242c7d789011d9e24fc7c08b0313222b8c5388e6b12ca12e40b68b3f0cfe090c4b28b4f168e05844f8849d04b62d2c2958541029e035c12e896f048a069c2d083eb10f6101424c855084873d1c5a584e315d6238c76d86050c320b2435482fb02a22a1206bcb47048e090c05b80d6960737845a186eb1aa226d42588aff1b6a09f41398daf1b821b845878aef15ca252455788c1059639d44a7800b0bd60bac74685f50bfa242c7d789011d9e24fc7c08ef90352238c76d86050c32231c17f892b113a2a140a84aef927e03220b6cb4702c205b206bc1e703d20e0c06b42e185c22a6a267cb4905aa133a49bcda910e10f5e73981a9969639fc27183d682af15540d48157040d0b2e6da893685730b2c15c4abd908e28ba16bcec305ad2a8e05f8440954313842da4a97857e0baa548ceed05f5110e5a3885f08852a2654282fa9493210c1b24a4791823a2a0eec1dd0a0d29164e9891a930b0b244c24a4395a21f8a51fc8e30bfa2b9a46dc8a911b5277649f80c893b712f4128824a939f19fc423849c939312dc53f49a78f6e08124c3c88b0fa11d263d386a50fd914ee3a4853a85e32b443f142c385860bc24c2c2fb0d51260e2d989a685672d044e882b292e721c4557472999ee1ca467a427b968a1ec4423827a92e3041c163495b9d4222fa3b6cb4702c21db24aaccf701fa33d22dbcedd0b7e16da4a8c7a7129524de5a28d9f09c22af2498c4f9019123f673488fc9247238c551491d9dba3bc247ec4b9153239fc2dc48eb92e63dd23a3caf9158d1c1620e870480d301a459f4013802e004c4914661909a19822f8c7b10e8d0bae2f882ea85130a2417545f38be217ca1edc2890be50b2e1ed82ca85870f6c16145fd948617f2471ca431d9122fe5218ec6855b0ab4523427384e6) (ReplayFast.packedGroup 6 0x2ec63c189b2919b2d3c48588cd16892ebe155847e95ab2ebc5a28b4f12162b525d7cb41015a02a45a48baf0d9227bc5a24baf969605a416f4bab898a2d0a5d4c8d1056d2e966b28b43167e333c3ba8a1a96bb2d2428982d30da119f62cb867c904f01f45ae403b840a18d401d882697472d2414c87c488af115c0cb425584aa092a5d0c29b0532196c4fc40e5967e096c02080e4973f367c25b89b515c92e767b3860f164d0c46149831097373d9c0e743059d7610fc1824a4f968618fc5c942df915e07ec195828d851a2a6a021cb490a42010c14a833b061105c60b882df075d108e2118a4f0ea52e5606180bf072d00de0568037165d2e4e5a181b716e606e22a4cb470efa2e4436388cf11a215225c8c77d14d1130e26188cf14e1130e2618a6e971f2d0434889d110d21b1c28846f18de2278c0e548938f82224a5c6c4bd0b192e2e48f89210712130c3054b898ba62a2a5c3c91711ad05b60b68b4c926f07845a28d9f126d2e160b08ae89707079c08b4af9915a2be42174b81968a367c50acdb509c228520cfcad3120d04860de8121033d13665a48513008213625bfc48d0ab614da594c36b1281279e4f38543164506ee3ab8a7d03752b862038818916f2d14569836c90b73d1c76e860510b6236a353cec31dba1814454860d116e1a9a46bcaf511ae2fdc29846ed84b2202a310c89d0b4b10fc776442199a2034c66740bb96960a9419a80bb137e0eec21d88690715105e1a483a5808e2d22035c06b0f4e2d12035c06b06b20d745078b4480d71df45a189e70a1a06641d2837714ca1e143c1806b16821b1c434863a80d7232433e82970fde108420b86e915c2095c31b81970c4212240e186ed10b20e245a78b4b15de169403583870b9e2d62577c5a115dd1bb63768b40919312342cb863c892316cc24b43a5874a1df45a18b4509221ed44f384f91686070446484c10c761b1c5a048c987ba2d2a248c77d0c422d0c5a288c913ce13e42488b4091932d3c2cb83591191124636388690c750e965a1804b1695066609081bd0331007e5a783a50921006600f801906ba0ddc3f94a3d80721eda4e2c39f0fde18742038a3d167d0ab61568d7704e609f46a88b931af11ac659f8b49083a271205ccb3f0d6202e2588c2d316211b6e16786da949322045244b17962e2d0a0e8c86903a12a865508b4496130b445844a3b920228ea47dc7c111f50af615e8b28965f004459747a5857a1e92178c90b05e11d1e48b874689a71b24269488391062cfa591cb2316851a4e3498b4291931eb43d388c896fb21145a2450585a61412009c00f00250d461a88b4092df25bc5a344c585a613122a3c5130a8d273e4e78b4a948b21b4522495190d22542579c51315e510be5a7842f0b01241e5a78537181a149a27ac4f5168d19461b981e9015201da2f0c9210bc1129e1b884a685cf0b9c328452f8a5e2d1a0bec90702f90f861f08ee2849b2d1c0f0824c91af235c5a74b7b803a00640e54b798046007c0e54b77968e1ed4423852e96eb2d241688b4a966f010431b4a498f0a0aec3c1826d0b8500264e98a950011220e38c8a488993018c31a43f995a62d1219bc4c907f100be19b802f06591fc659f89910d962cdc5a38b450f4e211c3de88830d3e19c43f882b08db70a2c36d8652966f2cfc1fb80b7016a2d245ba8b7711b2084c59b8b4a96eb2d2c5a48b7511b2084c42f828b05c12dde3388b4496eb2d044c887ab168926167a3898487cb0f945a745498a922d1a174c21705d11c4e566871296df009c2404b6d865a0a0c04d807310bd19ee33d8b3e96d70c0c19a4b698e4e081a4c2cecf0c321c244c2433596960cd45b9833688f32d2c46984c5169105ae5a485130082107423c82d30f6e187c145816a8813112c34e41cf9e8e073a201c4090806249a5b3c29b072d0f8677283d907c1073e7a781ce96cb1ed45698536839f2d347ad846f039d2d8e0258374805718d4102802b06e92096289882496c32d0c0bc853504c62c5a356c6ad168d2d7e19d83110612234c4b28a68962f113c0db804b162d00b60db802d050513d627a8bf5058125664ac81b1971606c25aec3c707352d5e12c828296ab01045a44b538a262ba2439c96d10e60e7a5a8c75715a627f253fc6d50f4e197245bcf791ece203c463885b887e3bc223fcb4b082211fc5b98334902f123456988b68f8b2d241a088168bc31f1439e436d969e1eb457b836c8957178425547cf94fe2d123d2cb29155d11663da87ce814302845a2404980921162398c90b11b915d65a4833b054a11fc4cd861d0f4907ce1e182a50e6102ce3c18785071102865a185db0142247c49081f2814302842ed85d901662d0226bc3470a6a05943498ac306ee0ca43f9817501160b8a22bc63f0e0907ce5a38b410f6a0aec22440b3968e1ed4363899714ca1122050c0a113a22d02050cb4903e6135c2ba855b0aca171c2e785db16820104289841102ca2d1c36380a1169a115c42287cb04ae18d40e18067079a201c4858734814302cc05087308d2706f45a841f389ae176c5a387b50bb22cfc4b781f3123e248415d41f385362d1c3da896f0d762d4c4dc89a916920a6452e8a6515a62b1c4ff885b03e61a4c5a04b53968e1ed44b786bb14ca2662349c62308262d3226bc5db168e1ed45a98b4b09ae1a4a5a9cb3f12de))) (q (q (ReplayFast.packedGroup 6 0x19a4325825904d610dc5c986b10c6a2b7c002889713fd0e8e240894d1699014e0298b40872b1e0c067405380a61b244e8849d12a21e0c192c78510f1014e5c78b41169a25444a68b41093a27441fb83eb00a6211c11d86c904421e0c3c2877d11020aec51d88591346221c00087d10db2121c42f829b1692085c3aa8071151a0c94439887a8643144c5a4428195f621b454a8532833f2b8c5208969093d046e0278b6c822f2d5c45e405380a62d0202dc19f169d014e46983fd0d9227444cb8919122a0aec4a8402b83523b0a00fc6c90056045c00f8b4f08a22f0c229885f09062cfc5a089d11692148402988d3013a0d64474899a80a71b240158117003e2d3c22884530906217c5a08b3f0bf6274408d8b49169a014c20f8ae11232266c46c80d7046e007c0158b4f178608f421e405396920a645e188a700b6014c1cb411b8056007c5a7845108a6217c2418b41167e045c2fd86c913a2046c1ac89150502107c4cd88d10ed50a065a4829917860e5c02988af0412267c5a2411b8d9227444cb88cf11a2267c5a2401f822e1b2400f80a900b602d40298b3f1682245c4e8899d03b61f6c190401f8056007c05b8b4d115e045c5c38b44803f2d0408b891700561b244e888ef133a18743dd83bf0236084c229801f1699046e0158117122e234c08d864903f5046e228811a822f045c3d38b44822f045c14087850f0602dc01580b5115e2d3c5a683890f850dfe5a582d116d50bce45685568503045c5a080b1025a2cfa08bcb41005608f411d82370442045c5a784511786114c2418b3f16920a040158117169e114422984830d9204245a2428186b20a642ce849310d216842d58281168a211c5a182ef100e0e7c03f841f082a0e8c49380470d010a063be88f8822f045c5a6409d813a00a40fd41178476088408b80a916962d241408b450d9227ba140ca130706065208bcb4905322d1459f8847005608ec1108281178615ec2b58b4b022e2d245a1823b0442198417741178fe610ec08b890b156a0e7c403841f00fe14b42d88788822f2cfc42386c90d3e0bcc59f8847135e20d446e84f31102045a179c39f100e271420f8ae100fe220408b87a285030a045a28b3f108e037407088fa850300ac5a28b3f16922d0c423823b04420bcc1108b4900562d1459f8b43108e08ec5e082810cc22cfa140c4cb05010bce5698a0f08e60a0429b863d1242132c3c188bd14fa286426142ef8a42132a140cb4506fe2b4c50784770c7a0d74140807f100d045e37f82a280572d040158b450d9227ba015c3d5169200ac5a588d30d920b4411d8237044214841ca8a0902d2045c01f82f305de2cfc4b18377168a20d43da8ad30caa24cc29b8359073d0e565a4852107aa00ac5a588d30d920b4447782cf047608841c1848300b6015c0298b3f106a0a645a287b51686193c25283950fe622b449944cb8c9e129631f8377007e1a021eac237047a2d3c1ac85970a290de65828b4e866f1e64182402b968208f411b802b169e165c2c4402b80562d2a190c48d0b2e241a015c02b167e06565a4841d008218ca015cb450cc20de45a48195080e02c414c8b43108e00ac11d86c904421484553864f066e01fc1ea419596920a64423802b0d9206544a888810ce21484190833687cb057458b42fd8b2e0d6417e4195832a2d0c42387b5005608f411d82210d922d241f1829914d212943c2878311920e242908aa70b16193c1908377066e01fc44743e38a1614d428042fd8b6616320cac965108e00ac11d822d0d922d2414c8321066e01fc33883e30682065404182fd0b2e12343ce8b4c85fb0de45a48299108e1b241bb8395119e23ea041c09101062e4a0cacb4912ca1b24015884706f20a641f18321066e01fc11d822107ca0a644b2859714fa065417e874087cb2b4c3ce8b4c87c70c4c20f8156866f105c494432196921074528428f808e1e440ca415796920c3c023806f0a9900ae5a28b430caa0de43da89330056259411d822d0d922d2414c832102ae0a643da841f080e0f8c4a586ff15360d74570415786260cec0ab865312da1b6c18e828e86431b2411b823b0e2e1c540158655108e0de4190811704b220f452a88928643217c5a482990f6a24cc42386c911261e143c183e3071218741f286490e82014c16f428f8c6a0dd20abc371128104765a181c116c500963c6819506ee00940fd805b00ae1fca015c321005604745a1412d92a22d1208ec0b1047a1a743f88a6880572d145a1877d106620c419087150e2e0de411d8237045a0884147885f11ce047408b812d04b22d3457b89e102ae24cc002854300562d241e382e18532132a147c28f05c10c8611e8b4d169216a44198bab168a1e143c1838900121c6c38c86c907c626e419b8a9314e20c8444045a98d922d1442384b487c71e143c1838907c6162c37c869f11010c861908b44894b1df45c88a730a16150c280449d8ce2212a1bccb41119a08dc5d980b7093a2d0c473885f16860de45a485a9094912765d9823d046e12744ef8b4c893b2b5459f823d168a211c33f823b046e0884488811d022e096411c8b49169a1e4c2c4848d093a26bc3c44911919a2ecc05a80b7176d1e4e42388fb12221cd23c4c3a30f261e225dbcb4905be2d2a5dac42d16952ece56a86c9168a042659f89af108e06b425a868f0212) (ReplayFast.packedGroup 6 0x2e4c527864b0abe15ec38243ef94fa0fba1fbc99108b22d121dfc3550ad62d945a24227854a1a72092c227123e248415d8a7314ce27a428a81250a6d089e1df8530813f2d2c2a1823b045a0474364809f167e1b0448f892105762a541fb8471044e01cc2a187c102362d140678abd11b21632033c377040a019c403411b969608ec11686c9016a10b436f811b0f5d1b0622c8b44896b0a4c556409f8d9202c4346822700e6120c04c809f045a08ec54a8543096a013c0d783770fde157c5b28b44896b2d0443486c9168204ec27d82a1168a12d43c187850712244c5a644b5909212d2346cad112161a32113cb4b152a150c5a18053047a08ec11686c9074606dc1418b410d820ad4294886913e204ec21d82a1044e2b343f1835d02ba1fca092c82f10660efc3e3813b09f60e2432d812517511b062b58b6516890dbe1b78af70b0d1ac61bb869d85260b32346c3bf158d1956485865486230c0c18844c3968600b426189ce86df0d54346836f02d90fae14d814a86df0964029823b045a1b242a18a93152a28641d18b4b168214a41b788690a0e10ec3b0868b0fee23644cb899b11fe0d743c287f311260f241f5817e86df1b245a08b4b045a08ec0db8b4300a602c459f836f10d2141c21d863f0fe514a65a0886909f50dbe2bd836f0a511a361aa88ad0ad62d945a24529968214a42988713105e13ea1aac355168519564d7899c87af02c43f84355969608f45a484c506aa0f5c5a58b491cd60ca45128f810d9208a475d87c91df217de2eb82731b3e36b46da8dc1168a13846eb8a9d1b5221c415f800b0bd617cc029843f1d9e007c7a3823d15ca2e045a68f5b08de00aa194c053168a08f4364899706ba1e9c5a4823b046e08b42db881708ba247c34182bb098a299c534854312ca198408e837715861fcc02b8089040a15d41c1832900db01b431c43d786aa014c73f87c90bae09cc0058d9f1b5a17ac5a58b4909c639ac77c8ecf003e08f411b85f70f061df444c8bab15ca2cb47c0898f0be60afc2fc87991d163a845a688d1087e2d1444d8faf0b6e2e041eb8a3e8bef2d045a288cf11a2267c11e823b046e08b43648869169a033c0fe868b0e4e141c44d842f0b6e22b410889e1146a16a22dbcb4f068a2ee4217435586aa2d22108c8ad04b2084411c435586aa02c459f8b410d921fc44d789a3121a242415d8951168904b65a080b1167e1b243f889af1346243448482bb02590d5632a8b4b047a13147c082d109c61bac05888011aa2007c3648ebb06aa194c42f85b7167e2d343468b408b6f0d5421f8ccf136a175c1398ce5167e2d043ba88991b5e36ac0e4800b0bd63d1c7d78345169a3d6c5a28d9f131e36d423784e1142a0afc6b284af11820bac73a81510ce617dc4a785b68d1b084c3f48893168a1e1444d46538556194a341c8ad0b6614da330c133037a2e4a32acb4101622cfc3be812c8c6f16c431b464b916e2d32296c84d168a267c3ab86710a5918ce09b8639030a06da2c6c8630d2a266a23bcb5512ca11dc5a4453b807e07040cb44b3857629f43ab8a2514de182c4fe88d9140e267c45e445591ae2d3a015ce7f11823a2c2fa8765087222fc76d86051152183477888c7101e3d9c7bc85c5088e0b0c55f84b31eea3d8c7a7889d1dda00ac76b414b94561f944ff89650c6d014e5a0864b169a18cc11b823d00a62be42c6853b047608b436488690d22274440984550b1e22840a5445588aa096436483a306a1192e5a68633046e08f40298af90b1a14ec3648a35168221a4348881302972d043488869029518ce2c68633169a1f345a246498efa28ba319c237047a014c5a785b3085d16a61d1858e8b3b21dc15d8abc82972e3c4e8814b16d116363d38b4482ab21a434881548a7714ec5a045838ebe155e5a68a370b0d14ee11b823d00a614ec348886915f205543d38b4488ef283423b454d90d21c3229dcb4d0a762bd448b8459168914ee5a78053047a08dc2d9842e8a671d7429d4515809e0964405450b89da2842278c0730505132e4348894898701cc04e44a58a8600b224ec33b062111de4b28b5506150fde53c884f13722b3429c405380a62d121f5cac90b050f565a0871b139a1442029c7a700a50e8e027854305050a9e4ff8beb13f500ae739802a84d7266c605899883db1d5c3ca4053968221a4029406996920a4c5af4053969a2d044e886c9054e2464341868d09e2014c59f80b1015a02a41d186c9045a08ec00f81ed107e2d2c5a089d1044226744cb8b490c3a234c02080690fbe1f744fc89fd053609aa034c84b11b2084c45e874f090609645a1809f01322e4c1858b5f12ca18d424f8068854f014c59f801f016202b405483a3169a1b24116823b03da2d240208b4113a208841ea89650fae01c404e8483013e0264153830b120220621eac01f00a62cfc05880ad01520e8c5a686c9045a08ec0f68a6914de236410988bd0e9e120c503849f013e0a9e59f80a9047608845a4841d00820f544b282a70fad0f5659f8b49008210745a58b41047608b41108a6914de234c46c85430426035c08e869309060a1c04c8068854f01c404e848301320c2a135c965061507b65a68b4113a22cfc41887830f0a216443c8b43133a265c07586c10d06212c3468b491696187452c8a5f00fe1c9c2888507145a196c0f682a701ea)) (q (ReplayFast.packedGroup 6 0x2c5a78053003e08f411d8237045a1b2454a88991b5e17ac047846108be2984241899b0d2a2cfa047cb4b169239ac2a18283009e2d0c0db8a071eb6129451b8a391f5e2d3c7678f81011e2d2c2718283009e339473f8d6516861ca477c846f1e8e16cc6da88691b82122c3708cd10be6286c2fc8a29057e1e647458ea10bfa248c0d48b811ce5023e2948487167e06f45a7835906ee2d143f9843b08462b0c0448ba7096a0812003c0a30262027c5a78355047608b411082590b0e15b42ab8543169604d42a985b310d205245a785b310d22a5412c86c903f2089c3368207000e02a459f81251086044c2cc881b1689001e5a780730b6621a454a822704b219b410381f90d92067c5a785b316962a542a18073047608b4110801108be2d240478141028e02f405c800703f22d3c43485a10aa608b45a58b89047a1b2411080a9024a02740278b4910721d9c21288c2833f120c59f81251086044c2cc881b168905265a4819f152a150c039801f047608b4364801501522cfc2458695009e266c0d78a610282118c0a48466833f067c0d78b6f011d067e116823b0d92007c5a48543098601cc5a58b4f147205040cf84830132026c20e8377074201f4556419f828611940a380bd152a2cfc05c86950022266c5308462826b04c41aa82590ada027c2c38305026209642ab856d0b0e028c3648487026a014c1aa8073026209642b68b431696027c5a783590476150c116804f06ea08640d78557169e0d645a58b49090e2d0c2a189cf033e0ddc3f94135952a096432084fb0a061a54418882f133a266c09a88d9117a2d12182cb3f01522d3c056848100e6120c04d809900a60cac5a585431472096411e823b046e08b41108b490986023c1bb8b45076e2ab421d80890845023e5a18259010604cc047823910f6289409e88d88433027402b81d38c7e1fca0cfc43b0d99028e0988355047608b405a80b1167e067c2a18b4b085a074c10c825900e6155c04e848716da013c051421983a6067c116813101622cfc11d83a30146160c24341d390d208b40cf854304761b24029809f169e04c451a858704b206dc5a183a316960dac0e98507087618fc3f941d3833e150c029822d013e2d3c5a58b890d920d5409880b1167e0dac11e823b0442154c2d0858310d2074c51a858704b216a43d785070e3a10ec14181b71686100c2168b490c7e0eec18e88c30882249a0e9c8690a8602c459f823b045a1b24243848b023601cc1d1419f8d9208b41aa809f169e04c405a80b701622cfc5a1848106d608ec2c7856d146e28d412c84870432154c2d085ab076221a40cf86cd0f5e1a2c5a5810f1726074c31f840311b20e6c0c988f4843302c459f8131013e2d3c2c78a37146a121c2b682590d9208b411b805316860dac11d88b50a52013c0dc8283060a10ec5da83b91696150410c430581622cfc51b8a35090e1b3210cc59502b9074e59f84870b4e23640c9419f8e22060632d816c8263027c5a7805302620dac4568355047608b41f8818108760ecc1dc809b10be01cc5278b4a83031b2443480b1167e1c441f883fd06aa08ec11685070e4e013c32d816d0a862db2023cb3f108e1b244d781ad0cfe27cc0578097008e196c0a5819f053625940e9413f9ce6253c74685f50bfa3e0423781a9124504c60988b3f0d9221a457e813f0e2206044348b3f119e2344532876b157a2d120c0c99b137226a45a28951108e298c0b68a310826196c09284710daa086209fc6c902622cfc7358775199e1f242eb827300163be404f8faf003e11bc0298f471f020c1446788d109962a746d785eb1eb606046cf8b2d1686359457285f3027d0c167c086c91cd61dd43e485d704e6002c77c8faf003e11bc0298f47045228945a18d6511322b946d78dab0bd607242f9813f1eb508660898598830304245a2413f931e0afc3cc8d9f0dd63544767830519ca2a82098c7c9115a027c5a7835500a63b3c00f823d047608dc11686c9044202b405484811eb62fb44348aed15fa04fc4568b4f0a862d2c15a83ad15fa2a4c5018b4916862bb44348b4f08de12340988a5f14a6233c46889fd0ed616c441f8b4513de2124420887b04322d6a098ce6b1692175c139800b113236bc2f58b4b16863e0477c8f47132e266c1148a250c3a3aec572843f008236ac5a2898f029607243d382bf053606042f9802b08ee2e0453487fb105a04c21d6c359092504fe0b68a35075a29c4533819313d627a441984a1027e1fe439343ad919e23443b5813911b22c1c4f5897c827328d451b88690d1614443938227040e04e4390873d0efe0d745378493105a123427342b18d1e0e5446c42198432257a098c2b102620aea1b7c43d168a123454342a194fa0eb204fcaf7013d089e0fc871f054104965868b4081471b24294409f844e0d541b7809f045a1b242b6812506aa0dbc04f856d04b2089c1df8a35146e2d0c029823b045a1b245a084870a52013c5a48283037213dc0e081bd14ce29c443f883110661e144f4851111fe2b1c29b843b16521ddc2af80a3085a2d2a051c0a300cd049659f80ad016202a44cb845d123e0aec5338b4b09020492113c36f0d920fdc3468355077e2d245a5809f1472014c11d822d0ada0964298825917262d045a18731149e192c2af857b100e1fcc02e82270c6914c659f8b491686) (ReplayFast.packedGroup 6 0x232c280848d12ca00cc0d089c6804b1b24012827b0179009600380a703463b945a586170342007c5a68ef90f9222646cf8da91aca0ab46d78b2d168a39fc6728b41001617ac04a802f1f5e2d3c5a180531d9e08f411d8237044200942d98871057e0bac2fc80d10aa60332068c58908c2117c2418ba5170223047458ea101a1009651a8b4f0b02124c230845f091a0c844fc89c10b62066c0de8024819b13145a440a7968a211c5a1802f169614d45a08095169e2d340038291047a08ec11b822d0d9221a43d38033015a02a406280d3019a12043f58345115a1a244f084870916000c393804f021e145421d81af102a208c0968377014e25ac5a4412d935e049633f86f280672d143d38847006626bc571867f09e6025c2cf4033968a1e9c5a08869108e2d3c019870f091a124c21e88ad0d1100ce5a088690e22211c5a18b4b0a6a2e2424382070916013c0878b4907ba26ec40581af06920b4c019842b00fe257c40340d19eb611bc7a38ebb087222fc2ff8edb11523bc430688c7101e3d9c0e78b491cd6227473981a90e1102561ac8b4e805f2d3c1ac8b49168202543ba81251d76014c21f802f0a86007c7c08faf1aca0ab40058b431d9e08f40588ccf19ca26d450d88991b5e36ac2f581c901a229f43be8a6e81a335443758acb0f9e0afc1758b4b1cfe138c2fc84391cd617fc3cc8e8b1d4222fc76d8985035239cc6cf8aa0812b39ac6b282ad00161f2444c8daf0bd6007c5a6802f0a860a845728dab039217cc5a186eb1aa23be43ba81251d7604b4029843f1f023d6c7d78b4f08de001c1488ecf1e8e08f411d8237045a339404a8553168a367c09582bf0f32179c5508a15199e108406280d1019a2d2c5a18b730cc204c40e089d6824b00bc2a18b4d1686001c148823d046e1b2409280b116822d2409a8b41091a24f456e892f126a24ec2498883115a0fa45a582d1085a0cd45818a4506860c5c4a441358162007c11080471689046e1ec83d309ca18d401f887b032e16c456d402f825a3594156800b005e1f2444c8daf0bd61b247358b491df2014c08d843f1d763e047ad8faf169e007c5a6846f000e3b3c7a3823d046e2d046728775012a154c5a28d9f165a17cc09582bf0f32179c09a801f1aca2d0c1488053047a08ec11b822d0172354437586931542333c21080a9019a130c0984135970227bc572412d847a0d147d786c9168a1e9c09a812d024904d65a48d65055a002c6da8b4509c217b46cf8dad1b82375c029843f1d76339408388991b5221c415f82eb1cfe2d2c5a08869108e3e04767801f047a138c32485f915ca10e45c085ff11823a2c75088bf1db626140d48e731cd504c61bb896712d504ae44c8d9f1b522d144c7887115ca02e653e82a1140a0dba04acb411aca0ab400588991b5e17ac21f8f811f5e3d1c21e8db510d237043708b4b1cfe17cc27185f9087217fc45486a9118e3bc476d88bf1d423a2c3cc82bf14522b944268a7d0c922e4409e87bf11b100be0298b4b085a2d044348b4d000e0a4436483fd065a00bc4f8843b0d160eec1bb82170172227c15d89511689023604a808c824b09ec05e411b969a1b2408d80b11682007c5a68b4304422d245a28ae3008d046e05e8395168902e63648b4110d208ec11684870916046c02784f0800f001c5a640a3908e23ec04fc6710bc1023e3258b4e8033022400c404982ba2d8a019cb49078a0f0c1e083c7038e05740248377090a106c019830c800f2d045a18131000e28d405c8221045a08ec11e801f06aa027c5a781310146001c0478869146a001436485530ace16ac2c3858f168609643b08543094a0e8c0db85290a0e1a2c3ff88d9133608a430e812514aa0aec44289ff13f62fac5a24125907e142c36e8551167e0574413839b040a031c3a187b6811f28d42c78869003e28d45a78053047a08ec11b822d0d9208842a183a3036e2d2c2838b8908761a2c1ac8493024a123452a808f057504965a58b4f0fe6049446c8395168904964cd850b0c3a25740ae40bd845226bc468826d133902e612c8586811f22144ff40078d9208b404f8b4f000e02f4047886503ee089c0fc8a3702620d5411d81250a221a1c345865b0172190c08983a30dca25842cc88cf032502f63648053013e2d3c003822d047604c42c78b43074614a46728543036e028c3e485d704e6002c44c8daf0bd6359477c8faf003e11bc1aa8ecf1e8e21a4283813b0d1602f42a985670b663d6c2c385831b6a1d843fb87290172121c1038dc111b2372c7c08b3f19a204ac3708229144a286c6bc8d51145218fc2a282bf0e0a16d41758e69066d02f6116823b1686001c04f8b4f0262163c1d186c910d2141c21d854300a62d2c0db835903a5023e1aa809f0262028c003808f146e2d3c11e823b046e1b241108b4301720a845a480bd0ada1d8409a8a4510d228cc5a787bf0d1604e428887270b6612b432d413591b229c42a387d7170a0d545a48041015202b4038818503f6027404c841d061502f600f80a306aa027c0988007011e2d3c51b80b91cd61f242eb8273001622646d785eb05422b946d581c90be635445a487291df2014c7678f47199e2cfc6d58b430dd635947d78ce515961f3c15f87991eb604fc6cf8aa0817308ec11686c909ee118422f82830906013c59f84870f5d023e3e485d704e6))))) (q (q (q (ReplayFast.packedGroup 6 0x502014c76f00e62d240298025054a08ec003822d169a10445a18b93005a1e74521856b0abe06f40334025804a22b42b58b65168900963648b4d16820094014889301661f0a014c00708222d045a68053047608b42bd83b300c20ef421d8869012a00a2012c19b105a08ec1108007045a014c0cf8411077a01841d98025169a12040d1898912262d120d1ca250a16293c04a807312c602320cfcb4d15ee12a45a2419b86ba15ec5078b4480530e2c12c8a4e804b00a4012419385d20f820c4c2530b96148c4ae41858d1e26bc4d941838bea39fc745416b99ca041c54e8ae50261058e6cf8b2c82bf272c53f415783f60cac5544149936a0b1a0a3c6bb0f79035e06b8858827f09b44ee413b920221f209ccd6d15fd04d658782bf126e377a098cb451b3e263c5578a1503c2377a096c2650fdd019e1ac806682572b4c341411f921e0dac2c540238046007435840d383c21db2068cb2b02be058c19140cd8ba22c4a063cb3f090e0fea061c7510f82091a060cb4710d2152a05dc9b904d5029e6e08dd680af09ac4ce891911b10096013832c800f001c5a5400990c620fa003c0250f822d3457b80bf003e00945a6800915ee029c59f80b1168202a405680571686001c11e823b044202ec1e380c1143a281411c86c905362d2414581fb0426236447f87851126030c5be816a8187182c3eb83f9023d030600f8025169a002457b80a7167e02c4110823d000e2d0c02b80ad01522d0405d83c716920a2c0fd82130182062449082bb0cae23640b58a66818311645a240bf86b2250205dc8690d922bdc346829b0f8202ec57b8291143a2814406873705e62d243838807018e052a05dcb4905161c1c0fd8ac70a6e084c0c4892111b20aec53380b989021312053c025169a001c5a28af708b206240518b4080af009402b8ad31689015e5a08025169a2bdc3e08ac7004a001c0c48057167e028c5a24057804a2d34003823d0d9202b405880a900ae2d2c50f87c115ee2b1c0c4892101722bdc3e085371686120405340b985762364534899b0c3a11da053c4c51691015e5a68395168900ce3cf86f080132c7c004402f838200fc24740099686001c1488053047a08ec1168b4b0cc200bc2d98009068e0d641bb83b700ae02241028b490a2613141818293099e1202004c02f06b22d045a68025000e00bc019800916862d2c02985b3045a08ec330801f05221b2411080b9076e10ec04480bf04421b2400f800716862d340128b4b045a08ec330802f0066014c14885b301720edc04480a70876062455c8ab512420aec0608b43004a2d2c017801f000e2d34019818912420aec5a482210d9208b411d866100a60a442d980b9076e0224053861d1302299c2a1811d065208142af80ba8183266c46988d90a66030408e8ab70da103065a58b4906062d041488205000a0a4c1548aad151a22ac51c841d086e2cfc44b8487029614445b8882b02ad02fe4ce89970c3a2d244698303151a0a6c149828b040a18d408e804b007e1b440dc887b12ca13ac09b85b110a620c424189fb159a14442388b3e81770a4c1cf40b9878e2d0c5a5866116820a4405c80c108660ddc31f83c5023a012c2a1852b064e0c7c5a486d1007e2bcc291854700ca22045ac80f7167e1c7434586cc8173260c04a40a795a2242c32a82290d1a26745a48b3f11a6282c30e830300820fac546409596862d2c3308a4f026e2d241818383066900ce5a18b4b00a616cc116823b0cc20a44216836b00c20dfc5a4402f845a08ec5a18b4b0cc22d045a68025000e0a4402986c9006614d41a38b450f6a2b4c5078b650d0606241ae8a21005e2d2c5a182e5085a0cd403080bb14f62d82017c9210032081426b8b490a260aec45e802f0ae900ce5a28025169a001c3da8ad3141e2d9450b8a2100661e143c183888067299c45e802f91a218f2012cd65055a002c01289b5113236bc2f58053167e3d6c5a080b11df202a40568faf003e2d3423780071d9e3d1c11e8b4b1cfe00bc7c08b491cd6138c019822d047608f400f8053000e2d340128b3f016208dc05680a91eb600bc7358b491f0233945a08cd11f5e2d3c2378ecf1e8e16cc04a8359092612345a280a7144a060c25940a79cfe2d2c2718d65055a002c4da88991b5e17ac6cf8b2d0be617e45a28ef916861b246a88ae50dd619844c782bf0f323a2c75085fd124606a47398aa119ee33d401084dd018602fc07d85f112d6236411440339b6a370437085f30bf200cc5728a29057e1e647458ea10bfa248c0d48b811ce500ce15080331449025602986c9045a08ec11e801f000e2d340128b3f016208dc05680a91eb600bc7358b4919ca3be46688ecf012a014c0588f8116963594156800b136a22646d785eb1eb6339477c801f08de2d0c7678f47047a08ec11b822d06ba243475d843f083a02e46cf812b1aa22cb415f86eb0cc217cc0158aa119ee33d401080bf01f625aa04ac99d132e18744698b4b1692138c7358f811cfe3594156800b136a22646d785eb1f5e11bc5a18f470172367c0958d51165a0afc37580410cc217cc3cc85f91d163a842fe8923035239cc550802106221b5a019c13d143a285c11c88d8805f2d2c5a78b43090213145a44025968600bc5a58535012a2d3c5a680070522007c11e823b046e08b43648025016e02d405883fd0902) (q (ReplayFast.packedGroup 6 0xbac5c088c1030610fc2718f81108e3b3c3648e7f1d163a842fe85ff1aca0ab43e488991b5e2b946d581c914520afc4608faf001617ac7678047004e3be44d7867f0162025a00eca25119e234429688d88033019c00c8679108e1de200cc01f169a196c047801d1cd63594156800b0f9222646d785eb14fa2b946d581c90be6088411d8b4312ca14ec029822d005e24142718f81047a08dc012807300ce3b3c73f85f9007e08b4110823b1686007453e802f12ca14ec0128007082208dc029823d0b621d543d08207000a081405f80730c720ce43da812b005a006429340bf844208ec5a1808f003e29f44b2853b00a608b401789051d9e138c7358d65055a002c3e488991b5e17ac5728dab039217cc73f85f914520afc3cc8e8b1d4217f42ff823d0b621f5c1478f81000e1b2405f808f14fa08f411b802500e62d347358f810f92001c52187e31d76262c77c85f6817f3ebc0238b811df2009c4bf81ac807f27e401f8a29057e1e647458ea10bfa17fc05f801f011e29f45a6822104762d0c4b2853b045a00bc01f8053047a359415687c9113236bc5728dab039228a415f8e6b001617ac2f989051f0211bc7ad8f471d9e001c4c5892d1df23aec5c0802a817f1f8c7d7893101f500fe11e823700a600940398007082216dc01687b50a4e04ac1ae8ac2803b138c00f8b4d047a08dc029802500e63594156800b0f9222646d785eb16863b3c11d8221045a39fc061808f047a08dc012807300ce211c11d8221000e08b410a81030cf200745a180bf005d0076181811b1686012c00e82150d92047431a803f0a86019453880c50e6625ec1b2411b842a0c0c0478b4d047a08dc029802500e62d0c0038411047608b410282a508fe234c534883110661e143c1863d1682025432f40c38cb639ac15389fd0b621d5c3aa874f10f62b940178207038236ac482889103923aec2f985f9087217fc7358d65055a1f2444c8daf15ca36ac0e4808f169a007c7c0823d046e014c01280731686001c208823b045a1e7404a8a29057e1e640618a690f0a226c7d780fb9702009a061c7c911322b945148d65055a36bc6d581c9011e007c5a68f81047a08dc029802500e6002c2f58ecf000e0f5c4c48ef90fc6011a05fc7570e91023e11e8025168613145a44073891a2b4c2c4406780ce009411e8b49098a2d0a033ccd1136a175c139800b000e2cfc0588b4119ca3be4012801f169a11bc7ad8f4700a63b3c11d8237044208b411e86c91f022d0c6b288991b5e17ac03389b50bae09cc0058b3f113236bc2f580b11f023be400f80531d9e01cc59f801f169a3e045a089b500a63b3c11e86c914862d24735808f13de2d12047c43f1d76175c139800b113236bc2f580b11df22d342378f5b1e8e2b946d5808f039216cc2f98a29057e2e040154073969e16cc6da8dc10dc201cc5a086c913de2d12039cae51452011a033c42f01862bdc5218ebb087e02fc0f98b491cd6019c4f78b4480cf3544572802f0dd636ac36b81c9058a17cc3e78d9f057e2a840154047857e3ebc5a68e7f08de3d6c7a38b491cd6138c2f985f90f323a2c75085fd12462e045474025968600945a0402f8106053a012c7c900ce2b945a28d651692138c02380b11cfe39ac0338d5104fa09cc3e48a9d1b5e36ac0e4823d00a600944c782bf0f323a2c7508ecf087e3be40178f81003e3ebc7a3800b0bd617cc2fc85fd0bfe22a435488c71de23b6c45f8ebb1eb62d342378923151e339437586c909c20e5415885b500e6007c5a484e3000e011c0588e7f1cd6019c6a8827d04e61f2454e8daf1b5607240298025131e0afc3cc8e8b1d423b3c77c802f1f023ebc7a3800b0bd617cc2fc85fd1eb62d342378923151e2d3c208823b045a33dc67a80fb012a2e02039c07319a225443c2882880e7367c16c4047805e3e0411e80671692138c7358d5104fa09cc00586eb004a3ebc00f80531d9e2cfc3ba89b5153a36bc2f5843f1cfe35945728dab039217cc2fc8073003e2d245a68221008e2d12039cebb087217fc4c782bf0f3201cc01340b39dc63b941ec89050fc2000c08d40478d922b8c0238108805f019c5a48d51004a2d3c00f80070822014c11d8221045a1b2422f8461005e120c42f88011df226d454e80b302122d12059ce7f1692138c735827d04e6002c6d785eb1b5607242f985f91f5e2d3c5a6846f1eb63d1c7678ebb087e263c21c82bf0bfe1e644548e8b0c1a3a8445f8edb1de2231c4078f67039e22743848a8f17020256330802c80e733946678d9f1541019e5a086c913de2d12016c5b306b22b0a014c6611685009e7678ebb1cd639cc4a788bf1db62a3c4c24025969a00942a18007004e2d245a68af7044208ec11e822d0186014c52180bf004a150c00384110ad6157c5a1853507de00a412c8b93149e07040de83bd054a019a014cb43169a10442b68555052228e40118953077a018431a8a4f10f601cc041809d16d5009e3e189211312247c01385351685009e15d8a66804b00945a680a916822bdc59f8b4508b2247c0514025803e001c208805304760884116823d004a026c5a4802903f602740138331068200b40148007004a026c0fd80271682274c4e58483167e0a445a6822d0d922bdc376856d0b0e09245318892805b118c2328143169a030c57b8283035e02fc04783770922) (ReplayFast.packedGroup 6 0x1132008c675057e00440cd42a387ee2d345a582c51692119420482a31682354413e82f104ea359415685eb08de3d1c3758ecf087e3aec2718e7f1f023be47358f5b12a2043444d8faf09c233944b88ad7039217cc2fc84390bfe22a430687591ef23d9c40788c71de23b6c4ad89b1103e367c22642a387ee10245a582c508ca1aec4238b410f522d2414c852111b2058423387b5054604341c4899707ae104404a446783c2058400185970cea16cc1ac89a1070a088c22882ef13ca066a232c4090d76198c3d988d914fa2e42162c3f708121aec43b82c511b224544cb89d1168110263d8878315790b9617285d90811118e575831e88bb0a9c2468b6687d700141f588ba882f01fc20b443795a61d1a217c33b084b107403d83968843291c190441f9ce60e8a20dcad70899105e02084168807242c39a43a386220e8a1fecd9f15890fee75d86a687f3367c6d443f790d22d021f8cf4711b50fb60b383ec87df0a642cb839e87db05844b743978532165c1cb43eb84b22b3a018c543124a00c21ebcaa707ae1f121f4c82516910c864ad8763064106c60d488fc807f16fc0d88ef305f60b2401f43e79d9e3b5a1f2cddf16861bac13a8ad7173e0dba1ccc39f0fde0e6459f807f083e211c2a743e38a1a06621ecc8d308220fb44cb43d791a618741f3899887a70704025806487a316842c88584860b39cc1824125908e0492160c44b05810f2e0fe82bb128909562e582548787097c342423f9cea12e20fcc4c110d208fa0d8c1f903610efe7628a6b1cd50ef62ec8996877712745a443b99682274436388690d850ede54a891a8257144c09543b19692138c5a54235846a2d2a1d6c3a106390e8e19083a19cfe3a1a19dc03703f501be5a4833b00dd0c3e5a48767061d03ce079844085b30b644598d6502910e2e12d87cb12ca251a047c08f16850dbe1b78b4486ff2b141becd6512e10dbe270897886cb1234569849286af168c2d6876686870d0c5a14355968233943ba82f4868b1bac57f4159886a05621a1c3c707860f9219cc6eb158902465a980910fcd0cde31a83cb07a2249a198c4db13e10ca65358658864f2d1433f8ae314990c8e14a82cc828b01640a24107820e22cc6b28970833f067c56b401f8bd2007a13dc2f105e617ac121827a812b02545a141df8492077a190cea3117d0c7e75188e2863b3a8c2fe43179d42238a0c1c8c103050c464608e8c861b1e640c143058f323a32156c2ad1b5d002e156800a84e709cc6d642f384e636ba178c27300150ba63b484b685bf1da426a42db8ed236aa16cc9b509610b564da85d6820f041c25842cb8c662d0a163cb1116910b163d3859c8077058401d4015802a2cd2017c02f16850b0616983e2857f0e0c16f42bd857a2a8207dc2e501f50abe4858734828f051c5a340d381a62d1a066c5410199039642380e485532d945a742a195e22d22146c2cf05190a5e2298b82806f0b5401b40c5818a2cfa0c4c41b0311008e1528022851f14145a442479206261a009c173002508ee14789b50bae09cc54e823b15ca091c4c78a96851f0da45a0428b93a221644d1428984ca1fca141c635089d007e2f5801e84f72c3c144401f803e0a22124c1070bad091e6d78dab0391090e6da84e1014d01be14a806e847b1e140c2423b801636bc2f541218a42048211cc9b50bae09cc0058d9f1b5a17ac2f98899165907661ab865283af21a435641d583b207540eb83ce846f096c128852e845b0b6415742278b6227da110cb43098209644ac421d883a2b4c1cb829b053221d210cc6c71681085e1e1829683f316fc47b41f789562afa0f9c25b0b621e3c59b41f190aa16620e7c2f11699071e1ac873a83733b3c38441b78526144c4d341b19d7616fc2d240098f4e210400441a38f4e21a432f419f8dd62d0a0adc83b169904c654c8e7f0b71011e0238921168a244c5a640478ea2011c5a3888108922d02023c047167e15dc2bf856f0afa158446981e9169204c45c68037168504c65a4828b0afe15f44698a9a808f2d0c023857f0afa234c0988b45119e028c5a04131968e07a40f38b49006e194c0fd4047999e26d42eb8273001633945a08775113236bc2f581b10346367c596813505d62d140f084e11b6a067c77c85770afe15f42b08751168635945d288d10262233c5a48e6b008e2a3c73f80670146138c2fe88e31bc20b2c0a88ec51dba18140db8d5108f21bac7c085c11de6231c17f815b122e1cac59e415b9d9e2a14121889d1ea210d47b4861302b506de1be8b4c83472d1c44081a283632d04345892116821abc3a8869f168906b659f80c5021e140a0d1cb771689067e5a2899112262d320cdc1fb00722cc20c0cb011325053e518821c82570b6c2ec85008237000c4e4410385a605e41f140fb8bbe1cba062c72503e1030e5d78b4a817f1b2400182c0808f39fc02340978af21574403408f83620a0a033ce7f1696060c2fc8a6d0f31011e4608e8b0ec900fe4078b9c806b3d9c59340279eb618345cd4025890607ec1718035165d007e5968b0e803b2d0c0b08660803306045a64003968a2d245a6839500ce211c001889b01ba038447d8b4080073594156800b0f9222646d785eb047a001c029801f169a0094033823700e6023c1ca801d15ca36ac0e4822d047610443ce801900062d0c04a8a29057e))) (q (q (ReplayFast.packedGroup 6 0x26c44ad80430772001a021cecf087e2d0476d860101463e040aa810a804f2d045a68007004e3e041dc83950c86226c02140f59aca0522013c027168102ae53e815e804f2d242898165167e01043d38007083a1b1c1b488691696354431d84c505a60a84595845f08c203d40558ef9004d018e14d812c800f2d040038063087e3b3c59f8b490dd62d3475d823b1cd60b540278b4b1cfe138c0b685f9087217fc0518f81014a377c0c38d651aa209d40a482f315ae072458789b112b63b6c08581558f6a0e5444d810d0891042e7d7898507ca2a3a052c0030c51028e5a584c508c202942af80a2800f3aec59f8b49047639fc5a584e30bf210e40858f8119a20b54375806313a2001c6b28d6d15fe0bcc6ef8b4d00223ebc7ad804108de107473583691aa2052456b81c9161e26c44ad8359087e16cc21e89a10c0216542c88d9f07ca3d1c5478ec307f63b7477c803f019a0b440a88ce5077608b40aa80f4830f29f42a4416d9692010420e8299032a2eb43ec41558a362552085c6c7167e018c4e88007169a013c0428b4a81cf059427e84f709b20a0a042cb490a260594020841d0a6a0b4c160844f0c3e06f4274829b042a196c1538a5714ba19a411084f480c72d0459f8b49169a05540d183690d8e07443d388690c7605b47c08395083a2d2c0218ad311360434305810b12ca11dc0f98ba080870da46a882d91f5e010c6cf8da880873b3c21f8ebb167e2d2411d8b4b09c639fc2fc84390bfe0b541b48d5105b20bcc12187a70d8e21a431d81d106b22d341ca84e11b6a010420e8e6b1b7a207c4d8895b1db63bc40c38b490006021403180e71df2010c1f841879bbe11244b9810d151e26145d1818682db196c1ac8041083a144c3f387b7032e14ec2d8867d06ee0714382853f091a081c4fe89f90342295c0b64155969a2d245a0800596020e543d38b3f0082068c1b489d102aa196c1038005114203d44b285130a4206d41538859035606020e9c0bd0f9506d6086860a81eb1b1c59f841d0f4e21a40e8863b032e18d403e80e301ea2e3a0c3c6c70b2e1e9c44d886906f218ec239847b0c9e071a052cb4b0a6a16cc1ac8165089e0d1c0de863f038e1fcc044808b0c6a0b8c05240a3887a165429a835902ca113c1a381bd005a10ac21980a282eb113c4ab81d2800f001c314402788963d1c16a82d905e6090c0888cf70dd610fc76782f109c236d42f68ebb169a11bc3218d6502922b5c6de881f05d6019c21c85ff1152009c7d78ad30fc60e541c440278dd6334416c814915ae36f47a3843f1d9e39fc5a58ebb19ca15141b18a4706423b6c77888c7101e009c44e81b90ce6367c2574117933e0aec0fe8645022d05c6420886310361662085c10d021620fa0afc8450efa07b20a3c26304a2000c0f0824a8263013c12c81b4824b250c56b411b889a0dba082c9d30e06057a075c1311d8503766b68344817b05840b384f4814f059416040a392be249c2d18492810b0b4408d400b801602145a786bb07ee1ea45a48b4b0bba101c1b082d1023502165a6808515ee0aa2042c3f700161ed442384271696000c5a482d10bba10b4355400b908e0fdc0058b4f0f6a1aec41f810d169a2d3c20483890f85002e05e800a80f30e2456987e280231ed43e6400f89c2207a005c6bb07ee1ea45a6800f16962d242ed8179058211bc7a3800309c60b4c29a8e7f1d761aec77c8e6b07ee013c204800b001e2d2c0278010801736d427087a713da2af46b28d5104ea04345318bab00161bac0c48171055a226c22f84610bda0c1c0538faf0be617e421c82b31d9e10fc41c81590bfe0cf419f8dbd1152207c4d8895b1db63bc4463880f004e22740dc8a8f06c601e412f82670d462a9413285910e0a2d4a03ccd650bb6276c55240118006176c0f0817904c6092c5a482d30a6a0f740d78175098a05c40c38481060e0fa41818079010a14f2007cb4d07ee10240078b4f0f6a2af408683890f85003e05e8b4916963e041fb840900221e9c55e810d1df210fc1628ecf09c63aec7358e7f09c21aec4f682751aca0ab41218db5028e000c0ac8dbd103e26c44ad8edb1de2231c00585ed0be617e421c85ff05fe00d400b816706b2037410680eb1682066c051800f052e08443cb40dd9f020fdc20480110f4e2af40868ef9087e0b147678b491696138c75d8e6b1cfe138435d89ed04ea359415682431b6a05646de881f1362256c76d8ef1118e002c2f685f30bf210e42ff82ff006a059c42388d901ba2d0205ec3f708122d0435d80bd135e1bf43818125053e04144d9401786b2005c2288014806b3d6c01a8b4c82b3367c6d440dd887e3b3c75d8b491696138c73f800b0bda39ac2f985f9087217fc3758d5106b23be47ad8b4d0b2e05645a482990a421aec1c4858b132e0f5c4e281db0dfa03720accfaf07f236f440f89b112b63b6c77888c705460bfc0ac8363113a2a3c0dc42a399ca25c46cf8ac481bb105c4de40359e8e11bc44d880f0c1a3ebc01a40118d760fdc00882630f5100461fb8b4d16922d2c16284651aa209f417886eb1d9e10fc75d84e31cfe10247c086bb1df239ac7ad88470546083406e87b30a96000c6b28275055a17ac0088f4708de226c6728faf12e22b5c27081c90be617e421c85ff115218343ac8f791ece203c4638ef11db6256c4d8881f1b3e) (ReplayFast.packedGroup 6 0x1c2c35286f90cb9043e30c80bd1db50386767843f0bfd02f61d0831e8103354413e8ddf05b209ec1798243161e39ac1868b4b1692138c0878f471b6a1bac7678d6502922b5c4b98e7306220eb40408d511aca05246ef84e10dd62bac25c84cd1b3e2b12040c31701023b6c3018619059102066ef86eb1aa22d0416c8d6502922b5c4b9827d05e6090c5878e6b1ce60c445a48b4b09c6043c1ca80df1f023b3c18b8edb0c3203847678b4b1692138c6ef86eb1aa22d040eb8cd105b21e9c6b2814915ae25cc13e82f304862c3c7358e7306220c5c76d8619167e21a4363863b08920104087839501be33946da8f810d1e09b457180bd0562020438586890e5204bc01a81511511038638482fb0069037e06f80e10f0a1afa087cb4103ae2cfc5a5816c821b2bbc3f940e79ce63a1c76780e7063e3b6c19483b0821721a43d380850d8e074a080c16104a20402044c089078e1fca009c037083a0d6415f80130cf901a65a48029020a03d40448068820b2c8c275853a81f70c0c1e9820480f30e0c1ec8982808b01141b48b40808b1ed40228b4d168221a44a587830f0a01e2047ca7f03ba1422022c7b5169a2bdc2018a27167e2d2c04780fb000605841288395113608643c288d1056e182c5a48965083a011405c838f08ed03ee5a687b5072a226c3c28449168103be511885281cf39d40d440e584a20104090408f811e002a05cc04108ad028e24883cd066d023e5a0836916821b1c0e880b912162cfc0518b4d12422d0402d835d009e2d245a587b5046e2bdc22485bb16fe08bc2a1802f023a023c1ba40b992262d32034c0690409028e5a687830f0a0e24489408f86ee1c12040c2bb1492222c505814a80b7001401f8b4c80b32d3c3da805a807f2d3c57b82a880573d1c767843f15cd00860e382930395005609e8078800f3aec21f89c2800b2d2c00a8005000e079459f802105ce02e45a4402180422d2c00a8005000e2cfc0278b49098a10742bc855d104e039a010cb4b002a0014003804f0a6a05940f28b97167e2d2405c820901de2d043648347089e00840de80f5120227440be8997119e045a010c1ff0406023a00acb4b000e00140f181e516920e0c59f8041047639ac7c08cd105aa367c13981e11bbe2d3423786eb0ea2013c5a086c7030e35440b582751aca05247398b2d161e0c3418883ad00b23aec20e816d0776107c7a3802b05ce0d7c3268ce51eb62a3c7618edd0c0a00543e68faf007e0544116802109de080458081d107d500565a481e303c2042c2be801480572cfc5a5805902da39ac003800503c2377c16a8d9f04e61d445a08b4d030e09d45968b0f02d63aec20f8e73062208ec18683ad1f0211bc77c802b0f9a3ebc5478ec310b500ae77c816d1e8e39ac75d8b4904763e04767843f1eb600aa02ccb4101462d22002c005169101567d781b9113a24aa018cd9f095d00165a580070ea22cfc5a0808105ce103c00280b900b201540f480e5010900165a68b4100620ee40024031967e001c5a68b4b168202040188ebb06d205ac11d82d51aa20b6407d818308721d4436388690c7607447c08ecf088a10fc08085ff02aa3ebc73f8a4706423b6c5478984810b1b1c0604031809e00c40424081968221a459f80411696001c3a8804f06d21b1c0e8863b020a144c26282d305821f9c3db808108be048c09481f5083a051441b81ee820b0b540038b4106d2354416c80fb167e2d345a580a3020a0ee400241059f023be421f836902d608ec75d8ecf08de39ac0b68f4700563d6a080c359083a010429083ef09f226f2051cb4d167e00c405140fb85e6058c09a40f586b20ddc3f940ab909229e4444402780fe0392003c00716922cfc0138b4100622d32021ca9314ea053a018c113021e2d2c05586c70c860444571804f0f4e07440b883950d1e21a405e82b10c7609b444585c3048e0a440188b4b0562190c1ca826d017a170c1488247111600044348113021e02ac36387a70c761a3c088817103a20104571804f11c20dac22282d11612030419680a5141221242a185b3029629145188a33020a29da018c229006214d4021403184da01044d98229134a26b44e98043082600c40a5849b13e902f6347831a814b02f427a854b0576292444582910716128c19a40a396961b1c0208ae3009e1e9c347886903a20da41ca82b10c76021411489cb13a61c0c05181470182112459d8849021a0aec524841311160a440a5804313ea126c09f40a390d21e9c57181a30cba196c3528821103622444ea877f0c6e2802042c7a70d8e21a431d836903a21a3c5a5804115c60b44222842d0182112455982bb14920004445889f16120e2c50486350202278a021cb4b08222ce43a2402796822cfc5a58007004e02140528b4d0d8e16cc1ac804f0f4e07441b48a43072a11240ba843d021a010a042c6c7167e2d2c0b68b49008210740038ae30f4e1a3c434863b169a068c1ca865b11b2052c14d8939111624b423b81fd057626640da80fb0891010e1c8813e804f2d245a58b3f004e0294363804f000e2d3404281870eb6240420e843d0722277423b81b502fa1b1c0e88395022e236445c4027969200145a6400785aa001c08781130156354416c82f31af203d456b81c9004e0ec45a68ebb167e2d2411d8e6b009e2d2c73f816d014a17e46ef8439161e)) (q (ReplayFast.packedGroup 6 0x564228b210ef6005202fc05f001e2d242628b4a80bf003c02285db169e017c5a6405b8016016a02fc0a1007d011602287b5169a2d044348af708ea1164490891f0575011602287a716822114042404596962d045a7805f001e2d242898045083a010416980a480bf2d3c5a68b4100be01e40458b49169621a43d3800f0a260114020816500d60d6426286c7010a1124085806f1092298c52e81bd038218fc38287e7148a12342a985b101ea27f421d8a31011d02962d983590112003c3638165008a01bc07f408b801e059403c8b490a262d3c1ac8045083a01045a086c70b9e1ae4037853b01721edc0cb895f166606dc102835309fe0c5203cc0451692017c5a68b41001e059403c405589220f3402a40798d8e2b8c3d3868f072a037c037844903fa1f9c52e888b044d01ae005805a80bf017c007804516821e9c035844880df1e9c434863a80bf2d3c5a08b4900f22d2c34786c7001e0594022850d0082095c43487a707c614d405382d30b9e171c037810b0892273c31d861d09a2301c30d81c309d2299415d89f505360f7c1de8593067a1d9c244849505222bbc1c3805f076901e60078b4f05ca2d2a037c68f0f4e112406f8bb080d32b8c520865b0ccd011659f86b9168100d651c8022801f003c1b48b40805700dc15f400f801e2d3200bc08b01e9003e00b806f008a2d3c05281cd1df22d2c0b0802b04a20d642d9808904c6007411a8d5104fa09d41798d65087e3aec3758f811d9e01e47a38395169239ac020823b083a056403481c90f0a33944b88d9f089a003c18684390bfe22a473f89b112b63b6c77888c7006902960158017169601145a7806f1692119c7a3800301023be421f8ecf1d76354413e82f104ea0bcc2f586eb1aca052456b81c91cd617cc2708b3f014a35440a486eb1b3e1132052c81f061a10e42ff88a9168225443c2839506b216cc0448263003a08d47c08035118e3bc476d895b1cfe26c2040c5dd022d01be5a68b4b00562d2411d84e31cd601bc6a8827d04ea0bcc6b28b411bbe10fc7c08ecf072a037c0a48d9f07ca2cb47398e7f151e2c3c18885f90e12018424c82fb0bfe0bfc01a406f80de01e65a58017168201145a7802b0d8e0d642cb82170b6602243d3886903a218ec37481990052146428f826104d2082c144406f967e075c5a040619d9e043a02ac1c100f101465a4852100de066402080fb06061ba406c866a805701145a78359169a2d043638b4b00560ac4028402b969201145a780551696005c5a086c703a200ac0a385d303c2000c131825510d21e9c31d81cd0d1e16cc05582b1045200744e989cb00c20a4452480090b7629a4082841315261dfc24b86d515da25d42f74061937e0ecc030820f066e2e4a03cc337092d00ae5a7802b006101560228b4f06b22d345a086c703ae1a3c3d3844905761e0c06f826d11020304424825b167e188c4348045169e005c2d98b4b1692010402a8b4103ae2cfc5a480410d1e1e9c3638869008a2d3c00b85b3169610b45ba80a480ab162c4cb89a50822274c57180a51116170c2098291029619d403c4051882210b41144017802e2d32018cb3f0d72000c0908117169100ae3638b3f0212177435c4017808a01440408b4b169208ec2718e6b00aa005c2708db51aa209f43758f811cfe17e46b2827502920bcc56b82431b7a00c44d88499169e2d242228ef91cd61bac7d78d9f158a0d8c0158a8f1ce602f202ac081002e3d1c5a584e11b6a354413e86eb008a3ebc5a78f811d9e177477c8b491cd6138c11d80551d7610fc16c8e7f1b3e0bcc2fc8b2d1b5210e46de85ff103e22a44d8895b1db63bc4463880f0e7e22743848a8f06c62b146b2814880ab01445a4823b1696138c7358081008a2d3c2ee8ef9045e2d04128801702c21e9c2708db51aa209f43758f811d9e04845718e7f05b217e46b2802f05e60524059824315ae36f440f89b1093217fc3758d5119a20b646b2814915ae36f40b08251005e01040018faf0632367c3328ac509ba33941b184af01cd01466a8827d199e0b64179824316822cfc3ba801701022d2c17884e11b6a17b437580450222359475d814915ae36f440f82eb00a2354413e82d905e6090c17884e11b6a17b43758017168235940a48ad71b7a207c1758111087e3aec7a38081008a2d3c76785dd1df239ac18684390bfe22a402a83631b3e2b1202ace6b008a10fc75d8f471f5e3e04767841f1db63bc4463880f0e7e2274547870880a32d24735830d087201441b18d9f158901467a38003022e3be421f8ecf0bfe22a46b286eb1aa201546cf805080ab10fc75d8f811d9e39d41d18edb1de2231c0d4805480a3339425740318dd6354440f81251b79005e00b8b4b02d9005e2708db50dd6354466782d9167e35940a48ad71b7a2d2c5a08111002e01140288b49021a0d8c2718ef904fa0bcc12182f10bda207c175843f1d761dd47c08ecf1cfe019c21c85ff148e256c76d8ef1118e0bfc02a867319ca00c2086c6eb1b3e2b12028c0171696020400181171691005e0228081168204445a7859706b21b1c0b08b4b0006172c1118b49002e0a64177839f0732201c20a83a514121a040cd81c3037e0144086412190d22544204823c822f10b416886aa82232cfc4a8878510d2102442386c70f4e1a3c4f9826d135e220415d87171346) (ReplayFast.packedGroup 6 0x1e2c036403d924a234c5a48013083a0a6416e401b969a2d04074803d15ee1eb40398359000a2d1c2cb821716962d2406084250026107414c828d00fa006c05f82dd07de1e2c1ad85170a3a234c1e083c5124a1a8c2a18b89009101ce3ab8a7d16a2226c36288d10f02189c53981350ee500f65a68005168e2d2c01e8a7d00e6176c73f8d650eae11bc7a385dd1df23e0421f8ebb021637845a48e6b09c608e42fc843900ee12340dd89fd1b3e28e47ad82730046090c0198b0f027226c46d4895b12e6180454788a9014901de75d8b491cd608e473f85f9087210fc0108f5b02720bcc1218b0f1362256c30088a90c1a01ac15c805b0b8a3de44ec88c7123a3b0c547878712e501961d38334807b00145a380730b96174c5a583590b2e2d242128013083a0a640258341007a02fc1f7851702ba04b407b806480e700145a38b4b004e042c6da84e100ee0d6421f8ebb169a37846cf827304862c3c17581291e8e11bc09f85890b0201cc7ad85950b5621d414d80dd169a04a453e8757027e01cc4fe8a3903760d642c088ad1eb611bc7a3800502162d1c6cf8273048636d427080771bc22c3c1758b4b087e3aec5a08a071cfe019c6b28439169239ac2718445004626c44ad8ef90066180409c88a91b5218344b98a8f1d86247446389d91ef2032c07385c51eea3e047b181791e9e108c452869107cd0376092868504be2d247358445061a3be421c80d51f02359406e8da912e6107c30088a90c1a01ac161805b0b8a3de44ec88c7123a2a3c76140d596921d9c20e828f058e1e6c086826508560354220413f800a2d1c5a581e703d201645a4413d90de274c1db4135940e1d32094c005168e2d2c1bc802b169104960bc82308243172c2ca8492822305745b1837680930d643f78049038d043e13382b4821b099439c839c805707a40f3802a80430d6420e882716f62de4010410b99ca0922084cf810b8904163af826f0ea2108a012c45f004903fe7bc84ba81fb1b2c39688df0ec21d4a05fc0bf169103b6433886f16b5039e25d80ca81cb1d2c0c988ea8197017c06540e3968e05cc0f38684814f291c73980e11d0e22a4575860d00c2029a06fc8d90d6d03662468a4c81af231c4528607081a183405540a58c1a3b0c035891d014903460068307085d032e02d82c2818310741cb40bf807a0d04184400f8dd6003a055c06b1ef202ac16140bd923a029e03588c7014e0b0a05dcf79057202ae2e2805a814b029415c40a790c2016a052c9ab00b502867a7808481233bb4176408f886a3da2045c80f0c1d02164078f6880f33b6c301407785e217b2037c2f10bd501ae7d7861480bf3ebc2ea405b9f5e032a02cc38300d5005e24f8016808b058407240378f5a10da013c35907a1006600482e8802b0b3c0ec400d801a00da008c4211695002616c82da800b001435d8b41000a211c0018059001200543d385dd0181003e0ef8afe800b0024002800f00060164001898d07fe0042007cb491682002420580050006016402281cd169a1e9c1ca8991132a021446c80270d350016001805900122d044e886c7001e0ffc0028350801f2d2c004840b001e2d045a4804105a22894363801912ca01bc06840198006003c0048045144a102c5a08b4b1692010416883bb0d8e29c4534854302ce21a4348806f0662034400c844e808b2d341ca87a70012000c5a088690d22197402286c7132223640378b490f5601043ea84d3063101160018b41169a003c004839500b2011400a85dd01be1e9c34888690cba0a044e886c7010a0a2c06b88490faa1f4c28786d5079607ac4518180802b000c02c800513a20052022ca75152629c201fc4390c0100660c684c8801f0024001800f0bb20162007c0031682016c0074011802a00160058004801f274400a400980060024008800f168100465a48b4d083a2c043c1878510b201043d380111102297c54088510cde01fc5a08b8f077201bc00c815b01c622840a940118f061e1442c8b4113a21aca004c7a70022000c5a68395008a1aec4238877157a0fb4004814d11b221ac01f4045969a0e545a480410f4e000c02288d9150221440a6831900a611245a0404580222d345a58395169201043d3800300b2299c5348b2515262a544b28b41171e274436381d1164221a4224806f002a015c0cb817f017e016c0e1821f01da174c2e580fc807f02ec13589a90dc629a453a87d70efe1b542d88ad90fd900c63a7859a80232d340018011169e2d044e880310f4e005400784490bb60012018c6c713a21e0c532878510b2265a00bc45d13f900565a086c706a1003e4e886bb10d2254443b84090649000e0078003169a00545a0400f969a00fc02f800f000615ec2af804502f2005c12881cf1692144c05c4017967e211c0018ad3169a1f8c490891f11f62d02001c00306d22d02001cb4f1692000c5a58045001e05e4128809100822d4c02f845f08c2120c5e3853505a60cec462837303d201dc4ed8303034a20e2001cb4916822d342378f5b169639ac6a8827d05e2333c16c82f30bd62cfc3ba800f008a1bac270805f169e112c7a3845f08c22f1c7d781791d9e14d400180310336359475d8159029210fc08b8b5d03923be46cf85f3089a207c18684390bfe22a43068ce5057a39cc18888ed095e36d413185b30d26005a035c1d90675)))) (q (q (ReplayFast.packedGroup 6 0x39cc36982c9118e022c6cf8ac5099a06c47618ed7114a3d3c0478f790b9a3dd42f182f702a216f2041c29b01dd01ee1ac8b4704a2058425f856100f602e202cc059169210740028b47000206241ac81611cd63aec0858d5119ca041c17982510dd6378404185db0bba174c2ac8f811df202e4413896514e22d2c73f85431aca138c4b88ad703922c3c4d8895b009202aa041c059000a2d1c05f80ad0152120404140bf800a0d645a3800102c22d24128841d008206241278469097e099c0f381e90aba02e428d826503662cc45a54049845600bc08e8809009102ae0028b4700022d240808f471d7639ac11c85f9087210fc30088a9169a11bc67286eb1aa2378423482631b3e01f2041c005168e3d6c0588ef9000205845a48ebb1cd608e46f0810b1aa2339408382f304a2034c1218b0f061a10e45a6846f031210fc3758f81015615742c8868504ba367c1338da9069625cc20f8e730c0239fc04140ab800a2d1c1ac800102c22d24128841d031202e4413851b169602ac05480ad169201041288225097a09e404c82dd005e0a1a055c68504ba124c577842b04ce1074132812d07360be45514059800a2d1c01380011692040420e804103120d640b080ab015202ec2ed8b990ba608ac05f85b30b0a12345a58059026e18e42d88119004229c44fb854305962c5414d833d061102fe0028b47015602ec2ed8f8101623be40008b49169a04042378f471cd608e421f8ebb02163544672810705e61bac6f08243161e0c3421c8d9f1b5225cc20f860111522d2c2718e7f00f9008620e804103120d64128816112ca11dc29d8ae904ae0e041c7895f0ece00844b540bb969202ec7c084c5169502ee0028b4700022d245a6846f1d7639ac11c8de102163544672810705e609440698243161e0c3421c8d9f1b5225cc20f843f0c0239cc0588ef90dd62d2c2718f5b1cfe020a055cb4d000a2d1c0008b490202009c2378f471cd608e40c48161087e3aec0858d5119ca041c17986eb1bc2093c234826304ce090c1a58b0f061a10e405585db0bba3e0477c8d9f1b5225cc20f8601115239fc03ec1071b5225cc7398e8715d63b0c48e807d118e22940458f4f00d6023c05d40ab969200145a38251048a079c0398b4a814b27647c080aa8127024c138402583d2079c01240839d0e2bac761891d01ae01f62708db50b7e29ac1bf84cc80f72594025407589060902039cb4702c2016400a800d01520902025c359168e058412880b90a3601040c4824f08d2099c096826505361c14429403d93a21a4458080fd0e4d00ce20e826500f60e741cd829b066500060198b4d00022d040028b470eae2b8c53e8b490bca21d414d868f1162082401e81790bb62d2c29a82d3094e12f458c851308c2140201ec68f01d2037a019c005168e2d2c01981790bb60b045a44033969a03a40008b410d1e23643ab8ae314fa1adc4458a01124a24245028592804727443614021885603ca00dc69116020412009c9d112020d32000cb4d000a2d1c1ac80130036098c0f085b30d7a01d401085730d0a05ec0bb878b0c5a000450f875714fa04944fe860b140e280c3dc85af0095008600283590026006c5a3807503c216cc1318121169600842e9855916921074006802302c22d1a011c023169205743824023972604dc09981fb0706026416e81c68043001400d8b4703c2098c0b086848037004c1ac8b4d000a2d1c074801b0abe2d2410e807b169600342408a7d1716244a00dc013087e3aec5a68005021637845a38b4b1cfe006c7a3846f169239ac2718445047217e477c84390046176c2ac8f810042359409c82f304862c3c4d8895b0c0222a40198ebb123a3b0c54789731b3e36a2019c8c7011601ac15c805b0b8a3de44ec8f5a80473aec5a48e6b047239fc5a584e30bf210e40028b47088a3be400d8a7d0eae2d342378f4700260d6421f810b1bc200f4246855d0aa616442ca8875037627f46cf806d053628e41398023048600cc58789b112b618044548f5b0c1a01cc0bc83c301a901ce2378f8100d63594161813900e500f60028b4716962d242228ef909c6003400d8f4700260d645a6810b00fa117c23084bd007a124a03ecb4900423aec73582391cfe17e421c846f087e37847c08f5b1aca04e41798243161e26c44ad86011152183403582c300b617147bc8d9f13b236a446389730dee2472039c05b1b5217144b98f79151e0b5c4ec406d8a82043a01ec41d09060cec1f9807b07560e6a00dc013000a2d1c5a5845308a203445a44013800a2d1c00d826303c21af403a80130eae00f45698b0b05362d2c036803d002600145a3801b03c22d2c3ab8ad316160a6c03a82631692005402c878b026e18e407184a50106156c0e3406d824a24945a4868511a6107402c855b05ba18e404181c680972e2c563403d802629f43ab8b4d000a2d1c00d807503c21af42d9826306b216dc1c281210ba6123443a89fd053628e45a5803d169a004c53e801b000a2d1c0f085b716961d5c1ac85b3070a12344fe8a3910ea0a6c2e9812100ea098c2a18b49083a005401180590f1604dc31c8343094a020c380403d924a04944698b49083a008c02c82dd026e18e45c9808302ba1c02009c005168e006c03a81e10d7a2d2c01e801b000a2d1c0f08b4b00ea098c1ac85431692004c14680590096) (q (ReplayFast.packedGroup 6 0x39fc0ea8ecf08de138c7a38a47093217fc454860d00d60ae402d85c51ef2276446386d3062e2a3a015cae31e8e35440338047005500f60028de1021600046a88ce5020e0bcc1218b0f1cfe01145238b4b09c600146f0810b00023544672810704f60bcc1218b0f168e05840138035001a004c5a6803d0036019c24c8f5b1cfe3e045a081bd038a14fc26e81c1120a0054157846f1df23d1c6da86eb1cd62a3c05383170bf618046b28cd1115204bc30683bf017901160008d51000a339408386eb1bc225cc1be8ad68037117c230801a807b00540028001168e05845a58b4d055e009c23784e3006a3be47a38de102163544672810705e6090c587827b04a22d045a98f811cd60c347ad8e7f1362126401e80011aa2001467281071bc225cc6cf8da8807b00cc053403b88de3d1c5a3825111be12fc3a8816b0cbe029c01e8068806b00145a384451695009e0028001168e0584009845308a22c6c2358b4b168e120c234826704a2058402086810a420114006833b003619442e5803b066e0a941914025838206f40e181bf0145004e0028b47000200944698013169600845a6801515c62d2400685cb0ba605845a0868f055e2364109874f019e0cac52c89f705362a7c241824f004e00b65a480410ece0c3c546851b083100865a4800d02c201443288020804b2d240028b47002617740128b41002a00040b082510092098c1bd86cb045227442e985cb17322b8c5a68b4b006a0154603804b037a10440e0802c809702b4131804104a205840cb80ef0536277402582cb06550156365822916962744208826302c2047c014804b037e070c0e080548097098c020825102c203bc5c9829b026e2a7c241404980262d340128e6b04720004237801515c63d1c0028b470bba3be42ed8f810b96174c0858d5119ca041c179825102c21bac5a08de11b6a090c27082af161e0c3402489af19a200cc7678b4b1cfe138c4d88499008e06f40e281d50a7e17fc26e88a9001208cc4b98e73151e0184463808b00d60ae402d85c51ef202147a788a51dae0efc1fe84cc809339ac11c80051bc2042c0008d5119ca041c1798243161e0c3400a8b47002617742ed8b4d055e2d04012846f1e8e3be47c086eb0b1624046b2897115ae25cc7398311075a03844548a8f00c2231c045806b0572016c2e28f7913b23d6a023c041127203ba019cb01006500d67358239000201040028b470bb600545718f470bba172c2e9810b1aa2339408382f304a205843758b411bc215942d085b304862c3c186802b135e2d2c023892712722ccc0a580350c69011e020893901dd00ce4e88691048e03f4114402b9eb639ac2378ef91f02041c2c589011aca25c456b89731ce60c441d680e11152183403582b900b617147bc89d9118e2a3c030402596922d2c0028b470002058412880130b96174c022852115d2003401080a90ca211a43778303066e069c0d282a5052a0b3426f892708560cba009c01500260abc5a6401b80ea2d1a009c02516962d340028001168e05845a48251005609143658685098216242718de102163544672810701a609ec1798243161e39ac1868e7f1362126423784451df213147c080151e8e01045a08f5b1b3e36a4009897313a2029a009ce6b1cfe3be467281071b5225cc053801b0d2217ec01180130a22081c391839280572d240028b4703ce01ca012cb49000a2d1c000825102d22d2c015800d048a02a415f402182d20afa00ac005168e0004128816106b2012446980150042174c2e58559169206545a58041083a02e41dd88270a4a146c31a819d0b6201c4012822b090602645ca812d012603ea012c41d06b22d1c1278265006606cc5984021802a0d640028b470092234c5a6800104a205844688021169206545a580470ad6157c0c4825d00da02e444d85250a36018c3674021802a00145a381611696008422f8461004a2c62010c0010092234c0028b47032a3d1c5a48b4b088a3be475d8de102163544672810704a2034c13d82f304862c3c0338439087e138c7358e7f1362256c30088a9169a11bc3758f811b3e01f200ac359000a2d1c02488d3000209440b0805916922d2c020841d002a0eec0108ad30ab602e441385250c6a012c0ce88530906046414d8b9501f5008675d8359000a2d1c02488d300b2176c5a48b4b09c639ac11c8e7f0bf210e45a68001032a11bc00a8f47083a177477c8f810ba62e6421f810b1aa2339408382f302c21bac6f0802700f6120c03b848d1b3e2cb458789b112b61804454807d0c7216c408c802113ee0a6c54682dd06060ddc37d407796922d2c27183590b0a16cc6b2807680f700145a385db00022d245a584e31cfe39ac2ee8ef91f023aec0858d5119ca041c1798de108d2098c1218b0f1362256c0554059800a2d1c0248b4d02c22d244688b4b001a005403982410426226c05d404986b200145a3800104a205845a4818900820164569807b168e10740c4835904a205842ed85d30ab602e4413896514e2012c2a18049169501ee03d857d0abe1a1412e80b904ce146c132812d0e0a020a03dcb4900f613145a5407b800a2d1c0008b4900b204045698b4d00f602c477c843f1d7639ac11c8de102163544672810705e609440698243161e0c3421c80371d9e17fc2708db508de3d1c3758f811aca25c456b8973083e) (ReplayFast.packedGroup 6 0xc02012cccf05aa339459f8b410eea003c1798091007601bc6f08b0f05d62d345a5843f1d9e04f435784e10136215c53e875700ea032475d8f5b1cfe019c58e8d9f1aca00545a186eb1e8e2d242718ccf19ca2cfc5a08775001e37845a38b4d083625e4523832100920b2405388c7006a3be455d802712ee009403084cc802f1d5c59f88570d5e2d3407880f90c621c5c06383491352187403f8017146228cc20980ed0daa116c0f8409b999e0b546728b3f16821dd400782f3012200ec0378de1161e0bac5a48b4b09c610fc7678d511cfe019c7ad8b430dd635943d28a47013239fc7a38b4d1cd61bd423180490592029c01a809b010502465a08b4d167e027c489891f013a2d341578ebb087e3b3c6f08b430dd6333c6728b3f16821dd400782d505e6359400a8085161e01bc1758067163a3d1c5a48b4b09c639fc73589b112b601241648d510f4a3d6c048409d81d2037a048ce7f1e8e10fc7678b4d1cd61bd455d8ed7006a276404e80910b7a026e02881508117022c050809a81972d3459f87ad15a60fd43b940c9969a2cfc4d7867b093d030e50680c181a6063c0c8830a817b02f41ac85dd022e18bc42f40a79e8e11bc04589d9013701ac054805b0571004e21f88a5000e029c009809a813b3d1c237809c80af101c30e8056817f08fc07540bd88a20dc414640b1899a02c2012cb43168e034c129842d16862d1c13181610bba0dac2d983a9019a02d40128b93041e04dc0ab40ad969a03a459f89af0d6a01c445840a59e8e11bc052409d8dce3dd404dc611015a026a047c43f011d01d656f80748137027404d82b8814b183405240b18146256c36988c705fe25dc55d8ed7114a1034308806b01620b0a05dc30508c639fc37a40b9918e00bc059c40d0c2201ac15c80b180b602a41a740ad9ef6042202fcf7900bd02ae7bc844681533de408440a79ea23d8a051ce75062102767c08ac080d73e04035409b9f02172203cc43900f1026624c85fe81271264300408f863a1802004c0090391021656b81c881072bac762407d82222d0a020cb010081008e0118b4080f70ce45a14077801e359417a819f16861bac2264075937229e429c407180e22cfa039c16f0255018e59f8775199e018a038c62b0d31003e0078b4280d339fc00840639cfe0a72030cdb5005501666da84e1053901567a3846f03ed01465a186eb1aca2cfc5a0877519ca35446f08ccf1b3e08b2025c35903d212f445782ab0c8d0126767843f0da5011e6678b3f168233943ba82de805735940158b42800f3b3c0034045969e2b4c1b640418f4e20743af854c807b099c545403b9b3e2cb201acecf087e09fa019c2bb12a100be2df8620805b10fc48e402b802a0ce2013c16105a2013405b83ae8043176c2258102803709cc0374015999e0d5459f401388de3dd2006cf51011d00060008b4f169a2b4c1b64005969e245c22a4001800a0004009802700422d1c0b08b4916960944015826306f62d342378f5b0d9600342ed8f810ae215cc2b18e7f1cd608e427185f9088a00545718f4711a6042c6a88ce5020e0bcc3758b411bc21a3c46c82130e9e033c6b28029090629644b880b3013627dc56b81c9161e26c424c802f038200b400d8d9f023500be013800500022d1c0b08b491696138c73f8e6b047217e46f0810b1aa2339408382f30dd6004c010801516821a3c6b2897115ae072458789b109322b8c128802b04c60dec5a688d90e9e033c52c89f70426120c01480b308de3d6c365800d0bb63e042b885730ac611147a38b93041e182400d8d9f023500b6401847e80373be45a48b4b09c639ac5478e73062e1804454860d00d60ae402d85c51ef22764463801b00c100ae0028b47001a176c7c080130ae6009c00081611cfe2d2473582391696138c2fc84451df200540108ae31e8e234c0858d5119ca041c17982510dd62d046f082430d1e2c3c46c89b10e9e359424c897115ae25cc5478e73062e2d3423780cf14b227dc14d80c9139e00ac11586cb005e3d6c48286011152183403582b900b617147bc89d9118e01844e8801a8057005400280010026009c0108ae3168e05845a0868f11b21d3c4698b49001a174c2e58b4d019e29644fb829b0ec211bc73f8e6b1bc2042c6a88ce5020e0bcc1218b0f13622d2c27186eb1aca25c456b8973151e0c5c73982390bf2126446888cf14b6176c7c08573088a3be47a38251049e237c01680db079e18044548f5b0c1a01ac15c805b0b8a3de44ec88c70d2e018200dc90112722672006c027000a00045a381611cfe2d2473582391696138c2fc84451df2003446888cf002a004c0108ae31e8e042c6a88ce5020e0bcc12886eb168237840698b4d0036090c237813d055e3e043478a5b161e23644d887610e9e033c6b2849914b225c44fe8ad71eb628cc51889730076029c36589d112022c0434884c710362042010c8d3168e00845a540279692004c00a8005168e0004128816116820104013826303c216cc35e81cd01a60dec2e985cb0ae202a43658229082227445a58025032e0674292850b00e229c44f3833b013a00a404d88030185009e0028001168e0584009801502163544672810705e609443758b411bc209ec1218b0f004e00d477c8b4b007a176c2e985cb0ae63e045a680330056019c7ad804512e62b5c6b28970808b))) (q (q (ReplayFast.packedGroup 6 0x2d342378f4710ae2d1c2ed8ecf1eb600946da86a112f2060c58e8b4b09c6131453e845f08c201d409e888d002e3be406588a90c1a39fc0088049118e276402f82c300b603fc7ba86e7114a3b5c55d897700561332012c009168e176c5a08b450b660d9459f86af0eae215c0048b470bb62d3453e81bb10ea27f414d8a370182121c30e80c5015e2352006c327167d001e0048b43168a000c5a38b49000e00845a54007887e2d342378f47168a2d0c0018de105aa367c1398d5105b2007c5968b0f000e16cc2708db50d4225e40c18f5b00122d245a385db1d9e011c26680a3001a2d2c27184c508be11842b5888d1df222a43068e7f12ee118c02488c713b2017c161805b01fe3dd437388a51dae020c0a8400780122d242898b43168a000c5a381790bb62d2c01084c508be118400381e103d212f40cd804d044a086c51e87a10246049c0a181411015001e0048b49168a2d0c0018b470bb62d2c262846108be22340c48359004201b4271851302f209740128f5b169a11bc7a38ef9168a000c6f08ccf05aa367c1398d5105b2007c5968b0f0dd62cfc4db841b06de060c767843f1d762c74454860d16821dd467284e100d2012446389d91cfe39ac37a8abb1dae22943738f7501fe02ac1618055000e054455884cc804b2d2400482d3169a0abc249859107220e343b38312801300245a2401988360dba006cecf087e2d2c2718098801300240068013967e21dc5a6839511b22d045c780410066121c48a8886801b00240018b4280132d040048061169a2cfc006887701d223644e880050d5e2d2404e805706b2245445187d103020a6c1e4827701b20e7a004c00d006e2d34002801316922cfc5a0877519ca333c16a800f05e63544004806f1bc22c3c1758b47087e2d0c6b28f5b0dd62d2c73f80670f4a138c00c8ef90bf639ac75d841f0dea00fc55d802d118e0bfc05c81511b3e08b200cc5dd0075004e0068037169a11bc7a38b3f16821dd46728ccf05aa003c1798d51001201bc6f08b0f05d62d2421f8b431aca1bac3d281831696138c00c8b491696138c6f08b3f16821dd46728ccf05aa003c1798d5100122c3c03782eb168e00346b28b430dd61e940c18b4d000a10fc01b8f470bba01440518f5b1cfe25dc2318093004a004c75d8abb005a0b240528a910b7e0542012cb491696138c6f08b3f16821dd46728ccf05aa003c1798d5100122c3c5a3800d1aca2d0c37587a500a2028c03782eb030610fc5a680050bba00dc73f897708c6024c7ad8f4710ee1abc27082b31cd60544041802d1b3e0b240528a910b7e170475d8db50cfe2b8c51d87f50ffa00c200ccef90bf639ac75d841f007e22a473f86f5157600b4463808b005e05446cf822c8027274459f88770d5e2d3409d8a3b14be033a006cb4d008a2cfc5a0877519ca13846f08ccf001a25e46cf8076801b2d0c5a08025168e177400680191d762d240098b4b09c63d6c77c843f1d9e333c16a8ce5167e1dd400782f300de378473583db1aca00540148b0f061a02ec58e8049118e0bfc05988a51dae2aec73f86f480332d340748b3f0d5e26bc038818480272d340068b3f1682027c01a400d967e2d043ba8ce509c237846678d51001a25e46cf8018801b2cfc5a0877519ca333c16a800f05e63544004806f1bc22c3c1758183168e2d245a584e3001a3d6c01285dd1df210fc7678e7f148e0264025897708c6012446382ff0166229476b808302a100366a88b3f16821dd46728de1199e2d0c6b286eb0f4a2d1c01285dd1bc22d341578b4b00963be45a08b3f0eea339466782d5001e0bcc6a88009161e3aec0348049118e3b3c03782eb030601e417f843f1692138c73f897715763b5c4528b4d02a2001c00680131eb5012e5a186eb1aca354459f8b410eea33946678d9f045900a616a800f05e61bac042402596861bac6678ce5167e2d043ba800f05aa0bcc6b28015010a01bc6f08b0f05d613845a380250b2e012c1428db5155625e40c18b49169600ec77c8f5b0052138c21f8ecf1cfe291c04c805880c32cfc42b80750eae29f45a6813d0d5e26bc571868f015a23c433b877080b32cfc6cf832700f63aec058404b96822d340148b3f013e00d6489891f013900a65a38de1169600945a08f5b168635940148b3f0eea339466782d5001e0bcc6a88009161e1bac3d28597050a36d420280a31d9e2d24271806f05d6060c21f809900763be45a6846f1cfe25dc2318049118e0bfc306806b0572016c054840d114a3b5c0418d9f00b100a65a186eb168e05846b28b4b004a3d6c5a481891aa2165c2708de1169a0abc014856f0b6616ac2d0825d1b6a1d9c2028ebb1692138c59f8b410eea339466782d5001e0bcc6a88009161e1bac3d280a312b6012403782eb030610fc7678b1d169a39fc4bb8abb1dae00d417f80611df2229420680131b3e018a014cb49168e2d2c0128b4300963be459f8b410eea339466782d5001e0bcc6a8800900de378458782eb0dd635943d28183087e3b3c5a682af1d762c747ad84e309c239fc008804900ca2d0c0b0852103c20bf4014847d0c4900a65a1816105320d640f082630052022417e809506ee11b45d38aac80cb36d4202897715763b5c01a82ff114a10340098d9f00c50186168842d00ca0b82025c2d1004e012c05e403b85a2045c05a80b70096) (ReplayFast.packedGroup 4 0x98c66782d51b3e09cc59f8b410eea33940078b2d0036138403b881f05d6359400a8b4b0a6a05e4357800313a23d6c230845f16920b4c5a6846f1e8e001c75d8189068e007437580370022004c09e83e11bc20934069844300323be40c1800d169a2d0409e8b3f0022000c34886af13a22c0400480230e2e045440288670fea1ebc0d6811313521a5402186690b0e03b453088e50bdd0036735841f007e22a43068025045a3544006818f11e60fa41ab801e804b39ac7ad8b4d08de001c75d8003017e00b446389d900be0ae402d80ff01ca05442df401f94fa2d145a480090eae2cfc00b8a4b09da0784230845f1696000c15389fd05360d941ae8367060e26740cd80390c3a014c0614017969200245a584c51685004642e8074801b2d0c027800b089e062c069400780062d145a68005167e000c5a085fb16922d2c0408009169202dc05a8481127e01ca001cb45169a01140048b49168a2d0c0018b47000e00845a5400796922d145a18003168e0624003800902f2176c006801103c207a40f38b4b0a6a131401e845f0ad212040cd804d044a202c0d7807d023a03d404b805d011900460088b4900120b4c5a54011968a13845a18003000e2d040068ebb1bc2333c16a8d9f04e6339459f8775001e2cb4587801f00122d2421f83590eae)) (q (ReplayFast.packedGroup 3 0x1c2ed8004800f2d340038b45000a000a003c009000e2d245a580211685001e0038ebb16922d2c2718b4509c2333c16a8d9f04e62cfc5a0877519ca003c5968077103e000c4e886af1686002c6f08979001a36d401584cd0146256c00d82eb03063d6c5a6846f1e8e00dc00a8b4d168200245a58b45002e2d0c29a8b49027a2cfc0088189001a05e400186910d5e2744580846108be0b4c2038361004e217c25e840103f210a421880870ea60acc28883d502622a4c38c8a82802b3be473f8977011e2aec454802d0c1a231c4ec805f0572016c07f8f750dce00bc0a8400b80062cfc0058350801b2d1400b80091686) (ReplayFast.packedGroup 0 0x2d140008003000a2d1a001c013000500060008b42800b000c0048b4d168a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800500000804000000000000000004000a000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800500000804000000000000000004000a000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800500000804000000000000000004000a000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 85, 87, 102, 174, 183, 204, 206, 219, 226, 229, 235, 250] 0x40008240800500000804000000000000000004000a000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
