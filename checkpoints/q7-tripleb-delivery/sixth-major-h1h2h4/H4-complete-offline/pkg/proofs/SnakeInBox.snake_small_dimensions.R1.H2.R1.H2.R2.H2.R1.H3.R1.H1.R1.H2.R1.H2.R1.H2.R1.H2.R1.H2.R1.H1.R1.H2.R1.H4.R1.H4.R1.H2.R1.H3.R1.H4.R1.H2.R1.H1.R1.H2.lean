import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6604c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744c821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c668cb)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb4561234)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e25c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1822844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x10c177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d81b) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1622b454831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2944a835) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1131cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3345686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2d459835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10815f) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61d439863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x85)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1de39c718c7)) (.fork (leaf 0x14227c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xda19426845)) (.fork (leaf 0x1722d44a835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b839) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb155b2b4)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c460881)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb956b236)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d436865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43582b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822c456831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc59837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f861) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2cc4a835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1cc31853) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x114195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x18622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4b88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61cc35863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x6704e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc31853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69853)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b44682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x118629450))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744d895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3182b) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2b45582d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c437851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1a432825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3284d) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2cc52835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a86d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61d439853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c71867)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x108177) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x17a2844e895) (leaf 0x138840))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x16e29c4b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b88f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43b839) (leaf 0x129822))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1942a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c4684d)) (.fork (leaf 0x108a0f) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1722dc53897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043e879) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45b839) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc5388f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11a804)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23a472869)) (.fork (leaf 0x1c22844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45282d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c63897)) (.fork (leaf 0x14624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5b036)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46417c44ed96b61daa274cab3154e122a273c82d145e27a2272c8a3114e0bda271c8e5056e23a2270c34f06960bd226ec35306a20bd226dc469087d134e450896289a30ca419782f886e70cec1b9836100f1133e7cd8faa877f0efc6f844cd877e37ba265c3bf1bd913261df8dea898f0efc6f4437b86f6341a261c37b1a0913061bd8d02897f0dec68044a986f633fa1c4c38919f1128e1c48cf688e70e2467a4471871233ca236c38919e10e561ca8cda88d70e5466c445d872a335a224c39519a9110e1ca8cd2886b002c6654433874231e2217c3a118ed10a61d08c74884b0e846394423870a315a1c6c38d188d10861c68c44871f0e3c61c43a5871e30da1becc29074a0df460d4413874a305a157cafb055d0a7657b829c85372bdc14d415995f605620a0caf70281027657d809c80c72bec031404b95ee012a205c2cb087d0fae2e38ae50f910fa623483e18ce61c321efc7110cc61b521eec6370c722c4a039c07305e90f3619d856f115e158a1e1ce051076381a1dfcde50002379a1dbc08300f100ae580830100560c221d9c6d517021b4a1d5cc4f18a215e21cacccf067e33421c4cced0cfe33ba1c3ccdd168e337a1bfcd090d3a342a1bdccfb06c633f21bcccbd19762d04649437581e6329a005c00b196e329c1bb800b073a0e8465b837518d231e4645800b07420e1465b83751972327c6508c93190e31dc1d58c6686ef31f459f8c7e86eb329c62f8b3718c1002e1d98379074231ec1ce8c6d072a31741c68c4d07120ddc1bd837f070e0dd40058fa91f4e2f72005c00b17d50dd61ba8bf8870f0e1c601437f86fe30421bdc37b18410dde1bb8c3087130e2461f437987420e741c2838d071e323c6488c7f18f231a46358c6118b2311c61c83b706fa0de460c8c1b182a30240b68c06876f30a43048c2487670e841ce83851946329464983a9191631e463583ab98ae313c5988c508753324c63e8b3b18fd0e961d28c050616301a1d2c37918110e86637835d18e10e761c2839518b50e161ce83a1070a0df41bc8c2b185a309460c8c1b182a30240b48c0687430e3c61d439d871a31221cac395071e0e2461e4395871a312a1c7cc33000630d21c6cc410676310a1c4c377070a30ba1bbc37b06ee307a1bdc37f06f6303a1bfc38706fe30021c3c38707123e9c7d28bda8713002c5f4438786ea2fda1c2c37706fa30721bbc37b06ee30321bdc37f06f62ffa1bfc37f070a3e947d18bd8870b002c5f3437f86ea2fd21bec37706f2302a1bbc37b06ee2ff21bdc37b06fa3e8c7d08bd686fb002c5f2437b86ea2fca1bcc37717f60de41bd8f9f1f3a2f4a1bdc00b17c10de61ba8bee86ef0ddc1bc8fa11f3e2f521bcc00b17c50dde5f8837595f62fb2005caf717bd00260048b7f00150db60048b7d00150dae0048b7b00150da60048b7900150d9e0048b6f0015001e0048b61001500160028b23000d0d8e0028b21000d0d760028b1f000d000e0028b1d000d00060008b1b00050cfe0008b1900050cee0008b1700050c2e0008b1500050bf657e8af9161d0be657d8af716190bde57c8afd16150bd657b8afb16110bbe0058af500110bae0058af300110ba60058af100110b9e576800a85cb2b5400542e394c6002a161c9a900150b064d3800a857f213c00342bd909a001a15dc84b000d0ae64248006856f211c00342b5908a001a14cc843000d0a5e4208006852720fc003428d907a001a145c81900050a1640a800284fb2044001427b9016002a13cc807001509de402800a84eb1a4c00342738d22001a138c68f000d09be345800684db1a24003426b8d0e001a134c685000d099e341800684bf1a04003425d8caa000a12dc5a7000d09662d280068493168c00342418b42001a11fc59f000d08f62cd80068473166400342378b2e001a111c595000d08162b080028407157c00141ef8ab6000a0e9c553000d073e2a88006838b153400341c38a96001a0e0c549000d06fe2a38006836b151400341a38a86001a0cdc51f0005066628d8002832b146400141918a2e000a0c5c515000505b6289800282d314440014167800e143c0024165800e14340024163800e142c0024161800e1424002415f800e141c002415d800e141400241558006140c000414d800614040004149800613fc0004147800613f40004143800613ec000413f800613e40004135801213d40054131801213cc005412f801213c4005412d801213bc005412b89d20022094c4e700110496270800882471374004411189b60022086c4cb0011042e238800882130f740044105857a001207dc2b9000903e615b800481cf09f400040e184f6000205ac279000102ce13a8000816309cc00040af84e20002056c26b001102ae1348008815305a400240a782ce0012052c165000902460b1800481130584002407782be001203ac15d000901ce098800080e304b4000406d816a0012035c0b1000901a6057800480cb02b400240538156001201cc0a7000900d60528004806701dc000402f80ea0002016c073000100ae0358004805300bc0004027805a0002012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x205c2148ca706ee10a4653881701820e3c64c8c81084a1ec41d58421074a1ff42098c13164e30521bbcc93192e0ddc1c740c198fa030463f482b849a087a359ceab0d663ab216fc2db05be0bd2414c0d3019e0bd2412cd3b0e3234f2411c3f105e9207e00484ea87c31c441f0476189e21d8438a82fc903b24ac4988b128ffb1ff46134429885232ba3e0c7c11edd20663e08f6c902f10a465843ab8756314a3d8c7b118c520560d78b490365204e72c83311cb520466c5878f1b19203e75589191d591e566c587951b19067e392819f05fa001417c480b9b9609446e448099b32366c6c58d8d1afe2d746bb47798ef22bfa182c3051601201e4bb8b0105960c02234c469160520165808309164a0c12401c46308791ffe54f8a99162510f621e8b69086d17ee58182c907a61cc22e8c4fd12c5148648a8911162514062808b06886b05dc113821a885f2bfc2c8851c8847119c0b7844084a309443ff8afe875308bc10a43a18b2218621cec485160d0e5633e8704871305dc10a43878cd61b921c2c54106430c84581437b861614821a0ce590682396a1bac961178a2572005c38710060dec1c4838d19d60e54217842300160e141ce83a1199632ec6668c7d07520dd463f8cbd0ba231421bacc5718d60dd463f8cbd0bf631821bacc7918ce31dc6468c9f06ea32ca211c423190e10d41bc8c9a885f10d41bc842f193e32d40058ccc90070dfc68a43879a4e349440183871a2d200e1c68ce70946130c235c37f1a250e362358803085232d41c6842f1941200e6648429195e329c6638cbd168632ea214c38d193a326c1d4838f86fa320a1c6c37d084632221bec429100620141c6838f0ffa0df2402c3ab18a9200e3d88c648ffb30942a08c228fdb375c0038dd88fd7384c0028e148fb338841708e228fa73b844ce8ede8f9b3cfc52a8f408f833dac2508f688f7b3e2c1b68f8c88673e4c0048f94885f108c64684330f620e746344423885e1ef41d584228f7b1ec463341d583aa2bfa3dacd8b03fe36323d8cc5f0b2631823d7c5270bdd1eae41688ec8f5314b436b479f8ce61c2a3cbc299051a27923c6c001059e0a2413f47878ae21daa1d8c3b10ae617ca3c1c5ab0a4e14823bbc8b50ada158a3b9c5ff0be51da633f85930eee07523b2c5a90b560bda3b1c9eb177a27b23b0c70504ce1c22378caff029e1bc20eec1dd15fd102e230840a8913122458347558b8e1d4e3fa86188e632c0c26882f900ae1492250caa509422c1a397c61d0df21cb631482fc8e572a844d68a908e4711142278b108e43114c0b984388e3b13bc17c804301e1129e25381e5035d1c6e06180c705e91c0620083ff05e91bf658189a306490b861708b028df723a45de88ea8df3187411b86188deb134418146f3842a087c5af87c88a63243429889028de307840ed46ed83aa076403b864583c60be2321c6430c8a2c4a375ca31145a28ac51782fd0c7a18fc58946e99e4628cc79242c192ca2e6c4b3427b84f60b0458946e5835a2cbc0d846e1887a2dac21c46db95fe12040ea46d98ada17ba294c8c70a511b1e51c8a3516251b063cb879116251aee3868b870e151ace494892305f900de01b8b00863f0c7c5814655933e1952357cd411aa91a4e6c581e71b191786315862d0bc11a4641c868f921a2e44483468d87ee118421b468b94be194a297c3ed0a5d1a264868b9312151a1e41c82f68d0b159429546838d3e1a0632f86568cab20042f54653886e2dc421d43e988ce0fa2328cf5306d23d52327c65f05ed14c611e85308c9b092c109464b907228722a2c7d50a8919264cd85108c8f2a2c5db8a908c8339f474946399dd60d9c776460b9eea182a31bcb6d0915183e3c18afe8c1b0fb424345a19606119c18f459f8ba6175c2d0859e8aab15547bf460b8aaa3df2304ca2d14562c4a301c5af0be1146e34b86790a3518061e58b108bd72b7c57745e195762ad458945a78dbe1bbc36b45a58fea200c10945a38c3e16865c386208b3f174c2eb861e84db1b4413686ce8b3b287c5e88a2284df09c413786cc8b372c0c23083208a9f153c57f45998b52158a2cbc66505f916565818467064115f639d86568af7127c244454d959215322b0c5bb15ca258a2afc6990fce1576389870c8ab71c4c38b8b128ab3249458945559ef20dac7bd45538cfa28722a8c7510e9e0bda2a7cac10a9b19f43bc454b8c322e5430d45498e9a1d2c17b45478faa16b42f7409f8b6a17ba00cc019013d15163f282148a871c145d48706855f20ec157453784b20bf2299c6cf17521b32297c52f160d14c615f82fc83d3362c0f48d8c8a5f1274245452b918e1d342da85628a53231417b452596060c8c5b3831e86470c8c58144d586d6135228fc2cd058e0bd227ac2d709e90a5e48182971211147657f8ac30ef1146e19f87410cba195a28cc7270e5613da28bc2290431145633c87048a2720e4481451192162efc484450f957e229448144f38d2e13ca286c7a30e5a2032285cb07151e2f2c5454509937226ec17b4507830a084a282cabf160d140e1fb85018972121227fc99313322c4a25ec4bd159e2bfa27bc91309ed13f64b9896b162513ee1aa835705e913e627188e909ef245c17e44f585a20bd2279c6791376195a278c70f174a1c2225dc4b909761dfa201c3ed08062ac427344ef822e)) (q (ReplayFast.packedGroup 6 0x29244f5491f8496087a34fc6a10d3e0bda3c9c5850f261dea48dc69f0d0124062b986270be523f62e389750ae6189c3ea85f291f7199c17e48f993da0ae44f348e1935e26c417b48df945e28c417e45638afe158a46cc2d3019222ca46bc43916aa10fa411c3ef10452356143827e918b2c1c24f8488916700f40c18842915316fc214486b936a26dc17b4869850a0a2c50e486788960f94205486586622c02431cf051e31132677d8ed7099121867588ec290bf11c4750485d9d0e3a82405ce871d351ff672f8e7487870f0c72447ed9c6a39223f5ce351c9d1f663f687d88f9b36446d247c19b2236aa3dec4a91af51a166b28d7a8d0735946c0446d88da35521bfc37f1a65166668d8d328afb0dfc696451f9a3634b2263c47110d63a72238c47110d23a22238c42110ce39da210c42110163982210c3c30fd6392a1e1c3c3084211c42638dfa87870f0c71b44218a1a10844328dbc8a1b13644318da689b3135c4308d9289af12a442f8d7c895312a442e8d66895311b43fe8d5688db0f5c2548d4287af0dfc2368d2e876f0cec00984dd076d0dfe221837f1a3900c6007800d0616017428f8030833f268c1eb40078fb6001c286419d8e3e06740cf44c58d4626c419f86790cc215f2251c8c10ad60cec3a1858d0b3111be19d85810d090f6e19f89b70e9e1a0a152c3db0549028e1ed80a2854711bc151404f88de013a0adc4c502b5028626280a085671364159429f89ae0a7a1bec37d09450eae1be8cab07561f34661444386fa110c3de8cac8ca319443e0486d90da1f02438c65110e1227e4368870913b3c7c798489b9e423cba44ccf1f1e5d225e7808f10912b3c0478748939d9e1332448cea91d7d223e7538ebe911b3aa475e488b9d4e3af2444ce7d1d29221e73f8e92910b395473548839cae39b2440c4c11c810efe6d883be90ff36cc1df487d9b12367243dcd871b3921e66c48d9e90ef35746b848759abe35ca005c00b1a9d130e0058d4c894732ac221437d89460df464244a399023262219cf81086511ae7c08f868183030469b4413818234d2005c0c1001634e21c6c4131a3d030643a846b0986128c060838d19d121d62098d2290e7104c69044339f0a10ca2aacf770aa91f067b387c090e33d943e048199ec62062437cf611031194679e865090db3cec32847b19e721ec23e9cf370f611ebe79a87ae899b3b7426644cb9db6132a31cced90c721f4c77246398c723bc2435ce8510d339cc433ce5d1017391c3f5c3c31c65130670084c0897f37fc25f44739bfa11ca3eccdf908e10f0e26387d90fd637dc1e18e088fd71fac70b47d98fb238921dfcdc5077d11266e08448884b36fc21247ed9b761082263c865098e1fb46dc880b1b991fb63f68dda90cb368c431cd8f10c335e442fcd6310bb354c3fecd3f095334ac236c37f1a31110e66083aa86ff1f341bf84a908da338465f844286ff0dfc68647cd99521ef66408c94874b30541d244cf98260e92219c4cf08661ef47c8443388663e62267c4cf0f9a1ef47c747cd88663e5a328c6511ea21f347a346518ca23d6a3d8c7b11e9e1f347a247b18ca23d623d7c7af1e9a1f347a147af8ca23d5a266c4cd0fa63ba2266c6391de9132e26587d31dcd132e31c8ef2899313243e98ee2899318e477744c1898213241e18e1089931fac70f44c18fb238b225fc4bf09820f0c70744c18fd6387225fc7d91c5511ce23984bf0786383225fc7eb1c3511ce3ec8e2888e311c423983c31c1511ce3f58e1888e31f6471343bf877e11c44058dd488e31fb46f14449899a11244058dd288931fb46f04425899610944058dd0884b1fb46ef4421899210844058dce88431fb46ee4413882613040608ce508e5104e1bf8d1087570eac25f84710892338a1d5c37f1a1d0e9621287b1075610841d284130ff91bb67a484691e9508b6114822d0f5d05463768afe80e710ec21f818700e501e619d809900f104ce19f817d02a204ca2b4c1770751158e19d85690ac51e7e388879e90b70cec04080788f531c543d44859867602e404c807890af0174581477786761dda3c1c33b0b521dda395c30b0f051a0619f86808dd71cac5834643945628b432186ea90ab16cc36c465580121952429c33b0b3114ae19d852a8bd700242f5485185962c0a130c25104c10876114821c89e70cfc27945038a062c1a427c5f1171617da26fc21516a608621b6c3ad06da113c26f409d805e164c04e451b9376146a05bc35d016d122e2458b06890b121458347818f022bfa3bec77d15fd1dfe3bf8afe8ef71dec57f480d800e203240dc00110350da61b48a6686d70dac56b484d800a2142425c36d09bd056633f815882af19fc57d81568137164c57d809a9093164c04e427f800209fa2abc0030aad0d9e1b389aa908f0cfc09943e386ce0f8a34ac3630d29211619d807886030c045804843861600c217fc2ff16010b1600282c488eb0da423a406f800601ba32bc33f0cad075e0eb8afe83b3076457f41db83b62bfa18ec31d16050c261848b00860f0c1c580430386062c02420c36d15d50c961928b02907f0c6c581483d95162c1a418c00915dd20be5438b06902f2a4458344eb951a2c1a243ca89160d11762438b0688530cec2b1438f801213aa024c0491601030622e80c1198a32ec3178cbc86ef31f42e58c7e8183) (ReplayFast.packedGroup 6 0x2b0c5494b9588d2118455f8a26971f15b441382f6971b0b2c5814b8b94b628925c4c7f30ef12e1603085a09707289c5d28a2096ff2a844d68b6e96fb1f442bb85ee96f715e44744b79863e0c8c234883b14392dd639f8aa715252dbe4f48b9f13dd2db63a48ac115252d9e26883248deb2c0416586f496c320e440d4b3595fe076c59a81d696bf2c0402183bd16a90cf619e8b108a5314a45494b5b935a2afc54949878b82261a539c7ef14e51cb6313872c96ab2c0414a844b06012d4e30e8b8f0c412d3e0d58091035d0476580828f0611046e08d811d16212bae3348a550d9d25863fa896095d3295421d82cb16011836583849b0c192a1e128824d0c3d23165838a8708022312543cb07093e122a462c4dd118926e624e8a8691272c0417f8b69060d21ce55b88e68ddb1bb44dc486d8dda21b23eccae9112513265758ae909911ebe37687ae8c732ba431c44cf899e21ca26cc9d70fb111ce4eb8472874b133c1d284d91b5512fe4eb84be9103275c4404413899e104a1c6c4cf07190dfe1d284cf06fd030626780c088e30e944eb84cf08e23a6a1e1c3a5099e275c1e147bd899e0e943de44d7899e0e9426b44c7874a275c26784c688430e9426789d7084239d22bec3a5099e15f2286c4cf074a14325a5c3a5099e13646d2446d899e0e9423643d7899e0e941eb4443899e0e942214379899e0e941bc44a9899e0e942548d8090ef002c43b4875801621d242fc4cf13ae0e9442f489f8dda227a328c6ed0ca121c637688708f631bb43d847d38dda1f4a44bcaeb112d2256575889489972ba426544cd95d23b442664b4995d63bf22dbcaeb1dfd05fe2d985b705ed054e0a9884682f705ec0bf82f4968f06140c382f496871a4c6cc4b4182c214f43974b3f927224d440b4b2d8f5214b438a8b2c96771d143a387f10cfa21a417b892b03320e5259bcaf907c62c42598cac115172a845454b2f8dae2cb65cf86d09653119c0c18436957b25d455e4b2784a21fec0ec4b259b1607f46c642d596020cbc0218306859f0b3c16a82f496472c1c3a48ac3105d241e2c4890689bf08a426f4b2195fe2b0433e8780963f32f43178cba963b19ac33481b2963726b446f89ec95cf21ac57382f69633060458bc24b04352c5641682fc961f149c3ef86ce961b093405e821896170e9426783d7104a1aba4afc9750b72257a584c45302ee2c1621c8b7508752bf64bb83af12c92bee1818af986560cb4588408f811a023c47245398a72148c1bd4ad38da61c5456982fc95ef39145818e671cd22bd64098e4d1c5e38e2579ce631cca204c71787ec95e312743724aef8ef62ebc3bc4aed819608a426f4ae79542130e41389e68017133c2618aed1a52065c573800a95db104c0054197832e345a575cef713663be2267ccdd0cd6337a1d2c3a50a6a133a574ced5131a3b4a573c38d0181162e2e0858b085128ee05e825314752b860bb8461088100ee0ba803a80ab015401b884295b70adc146890a95af171429f837a85330a645124ad58b82171417b4ad382da1e5c29889e482db0adc146890c807700ec421416982da05a430c4ad18c3e06d430c4acf971217c2566c62b0c5a2c4a55ec57711c92ade5c588ec95670aec15a88e6954b189c2c2861e90a7162c4294a9f8302094c1094a9d855609fa54cc03f10852a462c8854a951f1c44339870685330a6450e4633891e1232318c6330c622c4a546c7110ce21c3a545c9ad10792a2655f8a62866f0cdc17c4a878972123203dc09500f5273612589cc950b0b4c5804a798e220bf2539c7130e1129c656183ab8b22240a1becd8b0f3236321bcc37d06f20eaa533ce6314cb38e472647299a761ca469e41979a76065c69e4a6389ee1a3c28888370b0e0bf2530c673144a09cc3864a59922e161c4844a579e0e3c5a529c79d05f9294641b82fc949b11ac21949f9872a19f44fc4a4b9a761c9469e4a479afe29166b08d6884e32bfc338870d04e2183a521caff0ce21e04138870c9483362c3ce8d8c947f096c11f88e884d31dfc1348778848323b412088e4947b0ab44814a3b845e05ac10b4a379a761c7c69e4a0d921a08f448142258466089458846598cb2195a4fcc1bf0e19259e57f878912cd048665e8cbb0242049c17c49e38cae0bda4f0cea31d7101ee03d884493bf3ae476549d985ba26024ebcdf3106637d24e9c253139b060410949cb88c210fa156c2ad04fd186e0e181a30c3527261268212838b1b3c0e286d4938b3c2c4decf1b1e5526e644f87d30aaa21bc235860b086526d633486cc93571e2c17e49a98d2e1a6c17b49a79ad235fa231c463130514de2c88909052e14dc30f49a58ad610a24cfc213169e086213acaff0ce21e243c0426b84ea09ac3c0499d8c462e4430e499382ee113622686e09323189c2c3861e931f2c1c4c4c49f08b9261e2c68428930b15dc3ef85ee9307060421b49818302119c21b497d844a090c10c497b95fe19f42c88ac90ef125e63ea894e92e3189c2b885f2876319a452a89ec81930ebc31383b0818b031406482f492db2c042298047060125ae0eb8b4b03b1259e33a878092c31f3c4a7c6990f912516234843a926726cc35347738ada1dcc429493195421284244492f8b0a189c312492b8d4a1a8c17b46a78d4e10e2494c17305e9249e32188df0a5a213a491cb130c12))) (q (q (ReplayFast.packedGroup 6 0x11ec6488c970b5e039c5818ca50f0626b434d8aa106ba32d453b8ad915be32b465789750a4e315453c8b2f0fca019465b866b03c60ecc57f8c6712f629545d186171962328265bc35d00ca06bc33585790bde138c37d87dd14f2148452483b2996b2a8445e8b5a996714fc6274cb18332259262ac91318a932be63c808704522e5c0fe8c67017a08641288b2098cf2bfc4cd87fb18cd32b634d835d090219a464d843f139611a46548cab0a7613c46508251174619fc0ed80390db532ae5e388df0ce629445134ca98e2a29e446f8ca3906e289a64dc69b08aa112c5ea87150a461b4a3c1c0011952328c3c182f70d2e326a654ca8110c1329622981770dc1328e33c82f70f0716343c14ca1887e272c234829914f21c2a64fc45508962b4c38886d2993b050c0a486970cbe19dc63b4c9b85ee32664db8680992f2b944304151812e0542648c0b501ce324264acb0309a216525b6cae516d932464c08b02991f07940ef8b10990b02f46424861802e00442d78860991b13a46418a9299171d0c1e64c898cfe076a595cb03064a2cac1904c87802e00444304c85849a145a641c7410e860bda640c251043131fe331878918fb1c4434a4c7b89a20c825d5c3c5175531e60f18087172d24066268b811201225e6db87e51b69030644b80c116b234c2060c0c11a912d6669d8d3d16b234a263bc86b13c531d64f28c73979a279a638ca3111be31be2b984f88c77089c06a8177105518d631a863b05f931b6234843698d70fec0a94c6988d211845124c6795fe2b0c2c8826898cb16445684afb960e26b457d4c63960e13744c449cb87ee272a297c52f160d16fe2df85c305ed2f0e581806107a620fa034c56d0851014e4818bc3120900d617c86450116014c0348035016d00ae58083a7052a00aa630c97711d1259e57f8ac10e72259c4d58780917f22fc2894c5f92d631764078eb498b708a438d82148ab324742ac4c598e22199436a4c57811a06aa62ac82d10e5314e27b82fd106e24321d6c3ad1621314611480cb0429313e3fd8394989b15cc31385f4962b2a8446f8b1b16fe199458a4c4b87f20fec5bc4b3383622ccc0d9487d915a21f2624c0d5153d311e45c899b12b9037e05080de988b149c2fb4c439b1607e46c64c41895a212a5aec215167a086a43ecaa115f521e643e88791b1636346c18d7716ba35d261fc7010909306e55189e6981f08a410f4afb960e121c5da881695572b9410a49d7994e0ddc1bc41d390262c020e0c1d30382188244acb010e462bea3ecc60916262aac4f445b78fb216da266c4cd0b6d11ce2668894884b109423944138826352244bc0c11a9516de2db88968c7316dc78644c18c723ac476444bf897e275c2608e42981312fc71f4b49897e38f231cc6391691132e76684ca96f3035c6074a5f8a4a2de218dcb03144a288452f883b06352fd60af8c0890c313ec5fa4835906a21825bac22904312d0611480cb0302247a4c3c8a10ade261a598c8ad16e90fd645283f495d7114c5754ab782be2d02545ca8b160d22ce5988b068763112c1d848a98e7a15bc45443fd85ae22ca1dbc00d076d0b6e16d8c1a858f0ff4163472b8a7e1caa559c8bb130d00ee063803a8b031cdc2b3858108510aee15a82bb156e2aca61ec69d0f7e084a14dc8330535166626785988a5715b42c7852a987725d42d78962987309441268aef95de2bfa61bcabf102d30d658082cb0e46212c6014c33958613aa618c3f907f60bd2617c7f112561f22616c45b08ca3042615cb070e0211725bacae516e930a6391843a984f1c0413f4c2595422c1a611c7f10e9225e2610cb07114a2afc5454c1f957e142a2dec965058216f410b4c1d889610e260dc3f91539306676584ca982f139417b828512193056453858d0a21304e02f8842982308ac1108b10981f036417a4c0d8a6a0c02605c8a5160d302646f866713d119863308656980f28bc41b8a20980b0a6417e4c0395f20c22600c1cf036a1c3a32cc66d0cb10fd655383f4972f08a40d743f58e722e5a1f9c3f307ea0bd25ffc3d3073d2ff606b884489a725d42694bfb819a034417a4bf98fb222525fbce311c712fd645e899b12ea258a01ac035007206ba14ec83305392fce75a896b96923b1c31c406d85962c02035c96b15fd01a6034806d035d014e029806b035d0546010801b15fe09340a84bf18be62e042fa4a798e2a29e25f7c7470e8a0bda139c27305f92fb6556884093bf277c265486191c2208440d44c990c213225f5c81316012fa64ba89688eff1dfc5d1877c97cf16f463f8379194e2c7c05e8c9308852f5e2da856b0e6e2f5a5f2c17102ea0bd2032c1ab00ca06c25f1caff1aea20445f0cd7f1b2927162db89c497bf2a9c55e464583c219125eec34d093e12325edcf73097a3dc2134caff15a209a429b454d8a9a2bfa28ecaff0b1e1d3428e4bd9916e22ec17b4bd79176163c21442c786a20a1c1638a9c97ab2a8c58d4bb9830e003416b803d17712f4e01e83009013366c4048d751afd2f2610d8b3904252f1e4d68bc191be28925ddcabf0dd52ee617a871b10852ede34d852706f50df61be8a4105f92ebe4bb88928e571a6c3954b6396020c145b183028deb2c0422586f4817302e405d82f497570ee45884b9d932a18225ccc5b71e15173e2b982fc8b9b173c2e682f6972f) (ReplayFast.packedGroup 6 0x115422589ad009e050c33c8c990cbe1aa42a488f900c629e44cd8a58809f112c3748f0308aa01946b080191922209468b804f157e00242a08b031026391445e80b3016a01d438a8b1506ba1344048846908c23c4c71880670ff60e52048c6fd14c501d600c80090a82324427887fb192e018a033c897192234a42098d511ab621d41c68d311a8a35646b788791ad23614404887f1e66005c00884fb117a39c45ed8351101e3a5c7408ec100022bfc6bb86931afe36546d78449097e2214320888b17f222645a48e511cce39ec7478ea31d7230645cc8f1b1e561f4c3288555149a182c40c87af1e4e3c5c783896b1d6a3a7c7458e791cc6393471c84251b52368457285cd190d018e57f8c91003200242a084f104a201940278abf160611ec00b8011117a02bc0598015190a31e4268899b14c6000c03182f900ce056c05088490db619fc0ac870b142a105c4868919058901960048b03015e02d4073800100ca10fc18b880480cb146c4cd8065157e19a445e8a591935019617b8c83130d013e55f80091922120423d88bd00020064027899b003e00741b18541002200540328b8b0e2a1fec278406595fe32140f0806314c6019c38a80a109e22124593404f935a2a841b18abf0d522cc45b6814315fe078437280750b89013638a8523165d012e17b8c83191a15bc49c894b0df623cc21440198012150458180b501ce1a7434d8437133632b2004cb031922120423d8017002213ec45e8351015e02cc05a80e70002019400489ad00321a6434e869b086e1a34636804b0dde266c656404b979209444cd804d0a85006600c8091160632941b1804b00ee1b9433480a9135a2afc5818461009e266c4308b8a815310fc22a844b1336273a025cabf01222c0c6528363009602a430d80ff009e04244d688608213266c5c540ff957e0d8c581843f107e0c8422a844b13360cac1788b8b139e08a432f81f103ee30d41ea8ad50ff63192025c9ad15421b9433483f5100e2b6422a844b0762273c5168a2b09fe1f6c38986d480332bfc0f08aff135a2afc0488b0306c61b9428d85c50cfe053c603899b135a2a84216400993360d4400b801109f62c0c45e80b501ce0004004869d0d2e1a6c21b82f7135a134a004c0e716060d4400b801109f625d445e8561194a01941b18c91090211ec05980b50002012c0738b0306a225d445e8ca500ca0d8c240847b016602d400c8313087e11542278aa118aa173c550852d0e2a2cb436987e50fbe1f8c3ee866b169e06c42bc81e1015207c403b81f70df6239457f8abf135a19f42138af9122224544ea800901fd0066581835112ea22f4032801f06c602cc05a832103222afc00c8aa10a7a1e0a025c323107e0cc42348abf15421e0c29687150212048c2da82f70cf21c2c38681b504a2197c02585d30dad048e38a852d12ea258c4c28a81078e19fc33c867d05ee2bfc0918776878f1c2c0da83c6885b2afc52c8a6314f214f465084f10e160ec459389f50b26143a027c469154226b45b6899b085a013c5d1461b88c2109a048caa1160632941b1866b012201d455f880708aa112c30d899b139d186e0ed8b3503ae09442c9899b14b2327c30d8a62939f19f44d68763157e2a845c5815d0e2a2b4c0d185230e1615244fa8c770b1e143a403c9ad157e10fc4e58469100e10fc23489cb135a2afc550851b07ea17144308b8b195624e46334807995210fc4d68abf154219f46348a2d145621845cb84f7171615e44cc86fb11ce201c27e89cf00921c4c3694ca983b6171412886790e1a266c52c8ca898cf15d427c4b8b89ee314c2c4851090c319f421f846902ba27e45c38ca08b8b076c59a81d704a2164c4cd8ad510c10fd655f8c8d07ea076c59a81d704a2164c4cd85c510c32b4453145ed836206b43f285790bdd166e5508c6f16290f2634e86e0878f2fc42f885790fca2d3a091c1e10b26075a084c7150a5a05841b1853b0e5a155a07fcb8b1625019605a80b31606019426883210b360c8c0c88019134611a445e8351154214f44ba8abf0f06058c3398bc6809b2afc02786ef144a28c429e804c809f2f241288abf14c214f4026cabf14c5012e5f885ed0b96218200cc9a308d202bc05a80e7195a10b434e8805194a0d4400b801109f622f464889a3157e25d42b08c670f3e120405780b5060a0c2453181090a6a25d4008801500061c54025870b009a013c33f867d00320f240ea8849078e03fc0918218995b11a46488017002213ec45e8351016a039c0008439135a114c55086a917461a5c17b84d3179209442a1867d15fe093456a8c818b1a1862269c9750b6a134c2b68a8115b22b7c21486fb17e223d43218b94974725d45d14c678f3e0944278871514c51aa6572855116b506464d18b0308d2324400b801109f622f41a880b501ce064455f89a308d232442408017002213ec45e8351015e02d407380150d5210b440289750b721584269896514de29f40cc818b194a0c143cf878302ba05840018ca10ec2012c33f867d04a2013430b81d5003203fc42441918872114c4ba8c67032232c2633c69b17471e7c5508abf18aa15843c1815d165a1d843f28251043521863f282188f0713e42b98c528c2f1e7c62a85cf02ba185c59645cf8b9e13e230bc7610fca3202032c06515022182032c0b5002e004427d8351117a)) (q (ReplayFast.packedGroup 6 0x88410d4cd38e5a213a483c917120d33263a38cc899a328c4332884904ce0eca667c0d513911b4638a852d0da10dbe1af836f08b9330e6948cc28387070c2f94ccd8e92089c10a4a679c8a2c0c5808e311026299a665c9750bdd33262c78068998715f46614cc789ee15cc37d41ef83de0bda662c67f0cd6211a06ec8a501b9330e41286ae95e739145818e3b1c9a2bca4d0c9a11061214e2b68852836f06dc4234cc182be058c3338b1a836f06dc0d84929905a24a2392cc550b9d1c7e38f872505f9098e29f82f682b7362c0fc8d8c82af09840ab815b04c52e463968ab70a7a188e5c886228a7714ec17b4cbf8b26077265cc72d0be52626583834d1311328665085f2947f138c51f82fc8c6712cc3194051806e0142646c82715791dc64fc82fc8edf1dc43b78a1c990f1644564805290df21bc3054c3b92ea2284585448f960e123c259848a961716bc4cd8964912f22844cd8c3a884f321c646842686ef35441bb8b0a8ddb323437647fd990e1ff21d2c3771aa20e92444cc8711111906643864086ff0ddc1bf4471990e0ddc6a8889708e10f0e1bb8d5107851ef61bb8d510f79135e1bb8d5109ad131e6438d5106ee225c263457d86ee15f2286c3771aa214325a5c3771aa22d2a236c3771aa211b21ebc37707ad0de61bb83788d5f354435744a99aa20ddc25448779aa221da005cd51001635746b9485f990e35441bb889710bd155664685548c1732343054cb7990e39e265acd511ab532c66a88d58995f321c73d405180a2210a656c311061132ae3398a311091034e06984fa98070eb460149ab8f1226aa654c03f006132864c6830081a700fc0698030993f2c041d7896c8843354464383771c8a108264dc6931ae932664198804992f365c6b08684992307d458847c18f821092053c0a7036532367b88acb1ee5321e73788bd1ce12e166c288088f1f2e1458141fd92561fd43e441ed8f1e07b457f41f983fa07e417c4c85914225d44744b4395fe35dc6c18b42879326cc1e4460d960e0d34306437b8c3a17741bd49c5960e27142424c798c8a205230dcf171d6a186a371c08710290116022832f16c51b7636e86e3053131be5cc8f1a98cf05940b088df106e2e0a61ac16502c2237a5edc53506012f4e1de8bd2925328bc4f7417982f224a25e2c7cd09b11bd658082f900861bd25d1c965031617ba5c7c29506112dee4118b4708710af65178b6e85270a4c15e8b8283d7362c0f58d8c933f093406a899e96e709340bb822f017a087a15fc83717060afc3474b39821210ea59ac2f717b2206a598cb0308ce0b2c41f4b2781a2208a569c13902652936581846705ba20fa522c64503b9110e1bb8442832335ac6bf819085730a3415c8b8294872d2472844db8212136a4eac7c31b41273e2bc81aa938b2dcc244473b8e761cf417b41f389a207cc57c48e391c62f144734443963e110a4bdc3ed132525864a389550c31257e22583ed087d23ce0bb88f188a610ea477c181123d221e27b88f111ee2b4243fc873171e1bea43ac2510f6e084a430c5490aa2134c57f484994462efc5124807847e1bea3edc17d030613ea3e5c17902e613ea3c8c6650ec51dde57f87fb12f51c4e11383888db720cc14a8bde823f047c1a383e2875b0e8c1d64653884a36546d446518f221a5230dc96b1e0d17362e6882e8c2f25d42bb88ee884b225c21244d9912e1362224c8970891174e44b887e877f225c1df43c3912e0f0a210c897084117365d888168b8b2a54566459b9046112c22044d38496084a24cc22916b9125e24b884a805b00b40ea4481844e247a23dcb07154e229441e445585ba10b62338652884f38e47298417110639ec4438e8f11163a8c5fc8eb9113230644e286ec882f394c57b43f5960e2b9445c882e878f16b43e887c886833664404881114890cde25e84b9143d0b16084844b0ec509de2298177087109ce58c8b39139909c657f82711726290a0c8c6931b290566084844b13c9053e0e282730da9048e24c884a8213115458040ff943a2f3450f40fd8ff619f43c240df9cb2396c1a0833681bb2a845ad40a993962d4434640a18e1e1c342a08469107d0276128851c80130024580404b8f961f5c589401992ee25b2004c0090a822c0c05a80e7194a006434e869b086e266c656401986a222f4648801912ea2a8462a80a9009600242a0847b016a039c04e846914ba296c21f845508962a8427883b30cca19ac2cd8b2d0fca09dc3f181ab0a422dea04ecabf06a222f45508c5512ea1504648848100021e7c05084f10e16094433f86790cfa1b6c2e2803906a22a8400b801109f625d42a08c91117a000400a84f104a21b6c04e8aa115ca1aa43ea809112bd027630b85cb01fa037406f809c81531c44050c71518de29e2048c18b165d01d6389871709fd019e29382f680cb001417e404b86a222f4073848109d225d42bb88e9122e138c0048541160602d4000804b13961a3422a84530d3a0192025cabf135a32943ef8a790cd2146c033869d0d3610dc0258cac80cf26b455f83b3165a295426d8caa80cb29e433483b280c72b9439f8960809f021c0784019801215045818c91016a039c00c815f02c6013c21f83c908d21e7a00ccb0301ce329455080b5015e0064581800901ce10fc18b8804809f11542258b148033006455f88bd0002) (ReplayFast.packedGroup 6 0x27926cac17d05e904f609e86e491b3017c46c4bd18302094c6074ba787da10fa275c4eb17a2121a0fccd95089101963cc806503f1288e5138ba7144535e65a48d789b77110c6dd4dc18e36303a6dfce67111136f65e28811068536ee2cc8d1e8a9f26b42a74b2195fe19f44fc826b8ef209ac3c0454f95fe2b0433e854f164227e4135c23904d506765208b25033936e624e845c9a4f13d413b49098b2224225dccb031c8a204c69342d985b22ee214ccb070e7211ea135ca25053209ac17e4db7844e2d726dac2d304ed36ce49589f884eb2bfc3f8873304e934d63e08d35074936c60cc819b189d2e460af8b909b5f3ad42654dad8496353a05fc0bf17fd35063fa8d408e0f27fc3834dab9812394213acaff0ce21e2413a4807900e1dea6d4c17718a1369e3f886a50a7e0e526d2c92b13c5368e55f84bd0af520a64148bfe997b3a7c75c8cbc96db2a845b64d4999ea22246a44b3d82ee1c4c59e8d4a9b3f209c5b04c9f96020b4c64f4d9d8e6626ac3b546578cb6195a6cdc227197532f62398eb51979364e41c892a91ff23fc07f4d9189422a8422e4d8f8cfa0a62235c2d301ae03643808276886711ac2194d89906e03fa65ec4cb0dd932ee5fd882a972732ac4cd88491722264446f460f93362a9213ac60f172609d231accbd0c6a32ea4e7c6fb0942273a68ccd1917f92dde4c48b770af5361e5bb845c9b030b245ff4d7d86f2147a6bdc5870c4935e67288d479cce32d2692c4fb0a01344e04c88448af70d342bd4b1782d62c5a675c49f011a06ba664c4b119d5300e0f281df180526f6752885d13792db64d68b6c80df015c0374caf9ac235a43418d24958f3a9475c4347958e26821a1cd6109ae2f1464d84d883e7323c1a3834283e307cc0f88af89923058c0ae85ce8b6716cc664461b9b1636343da8c908a4b1344292419d833a34ea0b8c61b1e4d054e0b881528e3f34ec38f8d3c8ccf199c34a4c9d89ba344a384c53d0e112ee61aa8a9c8d131484344483582aa1d2c64e4147828e053441a45d38022003c5dc44bf8ba612fa1dfc3bf097d22062e988808aab0efc440446b8aaa11aa444ccaf111133d66578e90996b32bc7474413882632d2060c0c1196911266d784489963351c65846a991721aa224dc49b160d33b64d986e0987f30fc5834ca999da2c1a022c04516012f4e5e98b0080c7171c0314bf582c62fd243ec87d160d1cde4578736817702ec67a46598d2e19625f1c745136219ec48d41418cd60502533ca6717c506460c88be282eb05d4654496b92d6217475a474795fe1d1c2c787f10a9926f675c8eb5137935ce29e861c9ae302040d54d6781022162699ccbd197634cc0904b8995fe16445c443678c860d9c3044d65893a11726b1ceb91d2e3a8a153c2a704fd01e604280789abf033c67dc09319f5262e4c58bec9abb21245138acb0ed12d2e0b5848089b32d2c26c4d139d2e344a6adc1a103b52bbe57f8ac90fe22bba3e4c7f10e661f22672cac519c935666ca87c093bf3a944ef4a6794ce06421a1c3430c89355e74b8e9e9a0f13dc46f8d0705f935562a880dc972305845c84d5385fa10960028644874b0e94212449b8936137422e4d5191be289a1f9c49d07e611726a7c22704352a962c88ac9154a187c56888df1092289c33a88370e5935362da85b905ed352e113821a8c471cb4311872e9a93222c7518bf91d723064376cf131e061ba43764d45900226826a1c6af0d05339e0b18ce68c2f2ac430b48ff8b1223fc6294d418a7e1c12363c62b0e5a18b433986c7109134fe2c685a29a0f20dc416884c996f2bfc56485910ff62bbe33e8aee9533399465b4a679a6a3652167c2cf153128ee5338d0693af275c2218a3b192534e62688804995303446544d37839e06d43834d35902235da3e6c7cd09b134ce002863497cb2f9410a4d2f956e0bf247dc8fb0ec534b631c8f1a8f9b20643e64d2b9c622c045818e45102633a251aca351599070e0e185ee87531c6c1d44d279c9a0c32692cbe30d263652691c36305f134866d684489a3f351465842ff85fe0c0208ec3290239054e09b8152833b067469e47378ade1cda186ce63196d0bfe18682fe9a3b0f7446f43438686323a68dc51f0d5d34660dc81b28e6f1cdc2c54d158e8e214a689ce81084d2d160d68b45035d34463578d6a93b727744ed88e490331abc342460b9032182a687ce3b1c9934363428bc49a1725ac71c8eb51c9a3a7c684ce631a0f32dc7454af395e632da682c9f91809340e46f8a22992f056c002837c97c735ac6ba8be31afe325a680ce9f17e533fe6d4842499fb1abc6b58d7e99f701f44224c0396020b246014cf994ce32da286c50d09b130165308c04937b11cc26586ed91322e644de86ec87fb1c4433286d280b7016c05d83fc99ef161c2884cf5807a00c2679c23b078a048a678c0bd045220aa454c2f70ffb163445443c3878610843fe8cef902638ba676c4b319d7124c2454ce98fda1ff2496c92d10991cd639a873705ed339e0ae84f70b0e1922072cb01075e0c02071c0e501c60c020f6cd8b03da3632055c21301560852672c7f71061338e2a08842812f025c17c4ce18272211a66fc24d01aa084a36ec6dd14f133762968629109d336e33b86568ec30f8417e853d0ec133663d482fc99af20dc3474cd58e22198c36b4245848a)))) (q (q (q (ReplayFast.packedGroup 6 0x13dc11b8d0710ca266c2888c530b2612f43c7806b03020f3c1ea81e503be30a211bc975114215cc5f8823713361442160c09115fe2b9458380e508020ffc0fb41918f9e19a436a405f8cca28c43b140378122329c1bc84cf0182119c02f8b0111e2345c6e78d6f16862bfc3498d77001621ec5728b0701ca3ccc7af8b9b1d8201647188881006e024457f80e515ca2c1c20083ff03ed00de6498dc50faa2c7c1bb8cdd032211245a4803703022ba201bce3107ee2284673880f1d2e2bfc3498d7707da1ba47818f13080226cc3b188cd0cca19a423e8d0709ee0bf46b083310c92001434285930f8201ac2138c9d0c8a3a0401b835f112507de0c081f6853726cc466859711be11dc5de8ab10ec60a7c6a9838683ef1c6c1258c0e829b062c367409181220b2c580409188ce05340c08ae88097144428989151222148417b804b0a3202420a6cadd15c62e6c07289b315ca2c1c1f688a108ce2c0447882c1128e24fc0a68701067607dc5e880b083ef2b245f187d501f21d8c3328b8b0a5a073c2f786a10d3e305c13e8dd8829b02c45648be30616016c14d814d04fa0a143ea8c17053e241c07c8c5316de14b446d85ee83e307dc0f842c192ea017c450899b05810e3e2ba8d9c85370c2c14d40b18fe602c218ac4b707aa0e3a072c0e508ce260a187c9af1b3d09ee19d858d147a3722072c2cb160102be13686cf09ee271c439405f80be2b94583405f85ba119c56e8ae31736255c4a1895313b226cc1f68401015e1f6c1cd84fb15d20c2c02f88431b3e14d458088d90faa03e442a864f0ec502be4ec895312862e6c233896913b210041ff8953129a2e6c5718add05ba016423380c5134604245cf8ae9149205bc34e8183160203944028393015e14d41878331062a339c13d8aff00f632541b18d0711ba164c42d49a392a627644d983ed129a0b74233812b054525a64b4818115d125a61f689b30faa337448088cc91bb2b4432487e90a4109ee3f985910c3e192448a891104f61b5e02586d6919f042421f48cd91be165c3b189310cca12f4465c4f719ae0bf2464c7d50b5a33742728527109e189c46f88cb16de233446485469197233c465854691532bfc5f78b888b2f237c4f689290b2d20a657c872306111f4e3ea8cd280fb0be403e81ac8f23187437c8d1c8f072c1c3a48c328efb060422040598efa01642d0477d80b22b9458345a1960e22945dd459598e605621c9c0c5075e0e7a1b0c5210d1d0ace1b58b12856313944544183830636520fbc1fb03ee0be2157c3f719910a8679987d285372f8c2d982f6839f14b442781cf165d03e649386430ae62fc2057c3af105101863bd877d17662bfa02ccb6d00b2018407c80af07da0b741ab8dc881f30fb42338c3b05c210fc5b28b0080c312741f6845c80b32db4030859501f20abc57f883312ea1e0c2d687d519ba23f41b088b1015e119c4cd82b113660fdc23e818115d20a7c27b82fd1a0e192400288650b260a6c03582a10c8a0acc02c8dd485631e0c2338dcd1b9210dc19d816f0d3a0ac4250848b097a298c14f826d0a4e2382158cc551b86173a157c8b11a2a16b43ea89751066266c2c882af136637145f18ac90c92144c5b782f711b62e8a157c783130103e62ca8361116202bc03085ad0faa3374419846705ba0d5c3ed8ae9055e119c2ca87db15d20d5c16e8361116202bc07c85950fb60b7434640f9856226cc380812b00be268c07c42b185ba3722157c2af13660fdc23e870100be01544d180f8855f0b746e44055853e13dc02f8aff05ba14442c9858700d60bf468381e103c6001443282f900aa0e4c2d0429f8cca28c44f540f981f22934157829b053e0ac22cac5950f070b2c580459580c2119c5b68dc50b5a1f5466e88fd12ea20cc450899b0b2a26cc5b78931097a314c33289eb03022ba2343c687121d16fe2c884f7106e2b244874595906637341ce83711b2212f46e8878287b31994396432190ca341a095cac917c616443f980530a2620ec2df8bc3016316445688ac914b202c2030c061160102c646f87910a6d018609583ed07ee100403080b1018a26cc16e85c710660ebc46c870109f60cec04088451b020e7c2c989a311421924673891505461fcc5f18ac91b8e187c56885130a6e237c17b86650cea2dbc3b1819910922ab44698a4912d20b9c56642a396822bfa0cfc53905ed04ae4ec8060820b163448140619142370412885c71066119c58082cb0b2a26cc05883ed19ce266c6ee8ac90b220184324805310760c845988105065604ac08a819f15a20f6446f82a311ba2dba6eecdc104962bfa46ec8dd053516565808dc104a2171c4cd8ddd0b22018416585949bbb37041258afe9bb72f146954dd78a260bda6e0cdd7016210046e04dd991b62dba68eca2b145a3472030c54100c21862478c16f11e1375e4c082cb16011656233843f05da16442ca883b1592240a6eac2af0b290c8641d832086e30dc41b0845c9ba7234c27b8dd18cca279207cc0f9020a1bf25f0cd6917c233fa211c453084533ce2278cf29b9f16644128d1e9b8f1fcc1d04b6d915a2db457f824b1b8e02c420083ed10662dfc6e28dc1830237025e8c0bd17a1373652a843e827b078409e4dcb8d3a10da6e4c4671652365421b4dc780da26026e2c5bb0faa23f466e88de9b87058c0b38665029e) (ReplayFast.packedGroup 6 0x28f44174a4d8d1a2c0a522c44b16f513ae2758b06947b2afc583445588aa2c0a4dec9ad186d023e419808e87e733d41f9420189963adc74b8338836f080410581b693472c6c46f8abf0cca2dbc496c16d05f90eae56483aa9083317426545c5953617123e9c6650765193e35586ad0bdd167e4fa89028a0306642a843f3960e3d7c4c4850107e63a0474b8f03101e3a2c751888d19790f4656882fc85772d1c21b42818cd604dc29941dd92a2255c2bb89a31082032c6498be7099e03546538b1f06fe1fe40608d6f1ac214dc7228b03001621e441280d701b225241cd894105c2172c2b68573137a0aec4de80cb1346210458180d501ae03641cd839105c2172c3c685730ada15e44a482e1135a07c453c89d90c9e14fc0cd818b09e22c0412887f50ff6329457f8b2f0fca167c10d8593168e0f4457f84f104a22c040848dcd09b6048c232845b0f3e1c2c17e867f0006077446e828118050f462cb86d300062c743e9864485773d7c4c7839d07e63a0478186e907a20a2c4708bcd135214fc0c58f3313b22c047188d291026329444088851a2e1fa432082c1195e38e42248bb918123a2c20b8a3d0ff6313c5a98a5b14ba281426d848707fa1cbc566882d057624b21e8c1f114f21ba47818e451606209458f8ca7192625241708f3313b2193c694853f033615f42788b011c621abc3fa87fb102622046578da115fe2214224833319fe12e43208c091c762bcc6958f13082e3a2c1e84a3d95fe35dc34984b90a1a3c4c69583d1901e0f423e9c281054d193e0f88a790c9e04243ff84db0fee2d1c3b08001170e0bdc33c870a8c9f07c453c859700be2adc66e852d0fa609443f2843504361a745a386d30002193a4dec9570b41268e420839b1b21262e55f890c8f1b2c04225843f16f60a24656878c92d30b843ff484192ae036406b87010b41121e3f1884084bb26cc3808b071906121a0f7c25d03dd19b63f287d50431196e336865b1b4911462288c4092a71f9458c494789722f723a9c6651635053e47c814e8b8714fc2e187529213114c5b149078faa1a6459648fd8d32316247cc669154623e246eca4515fd236e5838ae50f0722e43c18bcf164505f60be84010879235e22583ed11ad236661382f491a7020c42c48cd907620fa464cb0108962e3a42ac2cb1605207e268804b01162d12279c65f09e51ffe08484388ff3209468f47f78d3a10e21d4c3ff08020ea23f4cd291a2e209468d47e785be1a323edc229093e315a1a4c49f169d0d163ef8cd4854b11a44af429d960e1ce4560850a83e711c4264880e828b299c657414182820a74152814483c7266c28941e183c2078c0f9834506920be23ebc66918351e3e4568bde8daf2a8c350c8b916b5186e3f387f70a4105ee0bd8c128a6f35a45a18d850681146633f867d03a913662bb89750be5134e22184cf1a62347c6b584a914ce0b0223ecf031a9111de39e8428888f27f47894427888e10ea211c4d71a690fd66bb84d88647160c214431d96060c745b5832287ab1a642ad86d687a332d444689bc874b21142bc89750df50e4e00684dd010a21121c3c99b12110dd658083a716a90db65838abf07e90d7e5bc84d2868f069c5ae42b38ffe0aca19ec22916190ce66b08aff1aee1a4c23843339ac22bfc6bb86931a190b564b98bec8583110c2678d311a3e147c3578caf1ac2135c1d28c9b0f810a8e2298ae0853712f425c8aff0b22039213dcb4719e100de6218d32803301b400c80370b4108de2b985f8846b1fd44bc41f78c360ccc035401980320fb44c041f587a212dc40f40fb863e03ec41f41f1905a0af20e7c10916290716256836c83070f2c1cf412b8e5a2fc200cc019006e1682057c64111150166527898a80ab15b45f84019914200642dd812b0faa00dc2338cdd112e266c47e80591366100402a818115d1016601b88970faa2c0402c84671b9637342118183162a26240488b2909f636441ce80af097a149c13d88e080ab017c27b8a630a2212f42c382fd119a20b43ed805509f5060e02f84f714c6144425e8abf0b0e060a095c9811366006401b889713362f8c23388c9025606045744183891612842cb40c595d22b9a058c445065a2012048c013002e024202dc3af09f602fa025c329065e07c200ccb01006e119c05888a10b8e266c4b18973018a26cc1ff8ce700320cec2c68c150e02060c46888d300b62ba45b7859715a228ac3fc88dc803302c445080c508020ffc4d9803700b2171c4cd896300320dd402581f715fd012e4b9899b11421fcc5f185911592321c324851311a2234c34f8b6f145627d41a3804a818b2c040c08467087902c65808467075e23644ec89b3080213ec05f88a10b8e266c062869d15d202c415140c593b22c041ff84011142236427d8701018a216c2c9864912220e4c1e883cb19ce266c2e383af017e02044d9805905aa327c67981c508ce04ac0c08ae8838b2bfc03d81cf0212111414d8c8f15a21fa43fc81c50cd22c741c38235092620a20e7c3af017e2014268836309ee1fd456841c582120b140e287d70c1103965688536812310046e4406b9b1636343da815b03ea0ce419e4037806e0b2c580403788ce00dc0c08ae8806f119c58088f105822e6c3ea80370f8a073a01bcae5160e03941f682c1173626cc02f8b011142024457f803708ce)) (q (ReplayFast.packedGroup 6 0x11024a3c309131a251a4a9c4cb1941251e1828535100a17c248ac5090af523662b58ab291a7245464248cd82ca05840b38ac91195229e636870c912322442258b009123084421c485f88d204ca425c69d086d0116580845305960112418c9a919b520be419829511be26b44f4482985962c0a228c467087510b6165842c87830f0422842a98042008c58182cb09a20aa42308b2a902f0b4c3de480995962afc4e247fd99662bfa3dec44b174d165652a85948f3b14f438a84f083eb093c23281f48f2f0b7c4c0478d9596122a0bdc0c7007a05ea0f1c5911592078a3bfc59113361fcc2e3861e8ea722e42bd47298466212a10bc2510fe2085a376cacb15860b92323caff0a9a1624564867d04e227e417e88df106e28a231bcaff15922c822ffc08d0691178620084fa8b6727dc789437b8a7e0dea134caff0a922b0c134459d84a21fec0ed41d78b2616440eb458b8d821a522bfc75305f915ee55f81c5176220ba2b2cb071b0e1222075c0eb1925151e10481ae89d71a7c36744db959614ba269c3fb086d0dd658082d306e9132e29a85f68853159c2bf8428897b3594583423d84b608f43bd430198c220cc18044a98b5e266c2d1448796020b2c5ed4413882634ec060838d1a2e2d5c69e446d859620a2211c4230581016e164805a88ab23446e9441787ee251a1f9c46d09a505ee008817a872f1f544a940b1859602c2157c2af160d0e462bd8b0686d32ddc583432594ba3392191c16519210c765bc889685cb2c1c31b848485b31dfc57f428b8c8e2c1a116c35311a5080e17088cc84030fc456940598fc60162032c79d00c9077645385b28393229c3fe41c5986e2c1a0d2c8c71349063646f82fd106e2e0a0a2c565064504ce21b8b51087d042e1cd839105c2036406b81330e02042c581878c8217035c06c81330e02042c4a081dd073625440a281a516010516580839b01ae0364099818d0216005c5f384cf0182002c06580d5163e329c64981dd0b9611ac68b8dcf06ee38c46b78d6b10f23614404888105c2236441d894117e218a431388df0e020514250848d08ba12f44d68b82828b0b8446c883b12822fc4314862711be1c040a281c5135a2f7425e8b82828b25045f886290c4e2c7c64989511d02138c39682e112921ca41bb8d6b11b220ec46f87011e6619cc5818e4513b2204c6948c87110a12a457f8d770c82051434987bd08921f045a48e39082e2ee41f98b1509b616720e2c70118c50636099810b072e0b840c641a590660a1c6c888e4831b035c06c87011606118416c82ab13960c941768b008267255c2d04125889610fa088c22b038904362658eb5101d042e10084a116f2035c5a380cb01aa25040ee85cb17e218b4313862901b2255c4a4839b12a20e5c1c882e1045a042c17080d901ae08042508b47019625040ee85cb17e2189c314895712a226b408687010ffe10e42068b14821b2afc40b410b960e1c0421b87ff187e11a424384bd021a293409288df056a0a2c09984a105c21ffc21b846912822fc4314862711be0ad4145862f0c5a19ac08584a1128225444c484e30ce61cb2085c0ff0f2e1cb441d82e10872063433581111282255c25087ff090e10dc234894912a226240d288e91602072421b843902161ffc48c8b03166e090c199821a8393080c57f4133908e19fc07f883b09d620ec423867f12822fc4314862711be2c1c25e8957090e11a44a88133039220dc53c8b030e5a19944f286951a8a0c74419894117e2254417087f50bfe086c32487e505ca17bc566853516020da41988306863b2a3c2a085fd063a19241728acd08aa2c02275caff131223942718b01138e1cb4235820288ab0cc41b4420394f21fec1d98695106226a4360858b04060da430c8b030a820cc418e43338faa23f215ac9ed198a2892116c40d16f5080606b8b4705c20804625843708c22c0a100c5cb01b2035c06a80cb192625040ee8b1f16f213ac1cd8c2b13462a0c22a8d29104a2f9c2678ca706fe1fe4060800b1ade21e42be86af1ad636144048b03168e3ccc4ab894912a20e5c1c882e104020fc43c6420181960f0c06a8bf10c52189c46f89ad104a329c6948f5d05c2151c1008251056a29a45c186270666150430c8203106e1782100cc93163e15f4357822d0a9215446418da1195e348425f82008bc326a41ecca7909e10ad6314862711be26b4316881716de2aec55a85e10ab6296c524836916360ad41ec43c3949e2a6c2434333947a2e0c18d88370ce61cb2100cd771e0639145818c93163e15f43578693045a15446418da11a9e35841998cff1a2e38ec5798c090786105c7298cf51c622fac746888310be3a944448ebb112211cc10086ec8a8f09f41428b6f14d22e0a116c18b045a151c10d4455819625040ee85cb17e218a431380d7168e115406c839b18562c0c2338ae916292a0e2e5839b03ba032c06c80d709d6268c4a08bf11856255c4a88aff176a26b440b8a951536189c314867d178e296c533ca5d1599268e6158b4705c21c0453a8a830ffe10e44a08bf10c4e18a44a489511346112c58044eb96f2035c5a3894103ba172c0658bf101b20e6c17084eb0e0210e422e848d097a2934533844b1601299e170843708d21ffc3138629178e26b446f867f144e211c33589eb051a19cc39644eb92a2255c2758b07179e) (ReplayFast.packedGroup 6 0x1e340d582fd1a0e314c335829300ea26fc1d9447d994a2c0a153c99b1142264417e883718aa13dc250878d121909c65808ae504e20094108843d08c22c0a138c0250b92214413b87f5157e26b40338907112e03544cd899118ce0bf20e3c57b160d05460a282fc80db054457f402996060a9c4ba88a100ce009410886e10a022c0c01282110dc200a423e8b0080530a9c5588aa1004a12842458b0312ea1fc41088029114201b403384f70df615e42a381c70d321b841388b69160109c63468981086e11a41388aff0cfa153456489f911fd14063928b0108fb114c48342a7854e01b43bb441d88d2119c50f883712561dc2124c5910fe60922153c2a70b922b94611431d88c20c721fdc2dd0d190f8e2c8899b052d0e0e4cd83aa854f009415382e5160e084433e826716010c7616e8436854f009403680670422172458182a70fe219f43768b01194a10f434c890708d225e417e870d0abe2b7457185890e2e1e144c785590f3622f403a851085c70bf44d585890f090a9e370898116d22c02124c77f133609241e84267945e20dc1338336850717742ea86fa80db2c0c012821100da2b24141406d91421efc012821100da10dc4c0830f08d232cc5f742838e922c1c170843713021a342348b3a84cf11a421e41059176041211acb0709720b92107cd25160d074e14182a680cf2c0c012821116021b840848453066500b6337865680532c1c57285a0804b224410785c9136600a40e9802507ee0ffc2008b79005a019c5df8ab9158a08d45188267112e30ec3dd8add12c226746ae8acd05c6017a133c02507ee08d451889b30052099c381802884cf1bfc424423583a600942e489b300520fdc4cd82351322099c5c887030dfe237c42442358b921edc3dd823484cf00a401283f700ce083c5658ac5157217244d981d3005a266c4ce86190c461da4517884904ce2b7452d8acc84cf00941ff84010639097e41082f680cf2c0c014846703a600944cd85c907060fdc4d982110fea26444ce86190c52163446f82670f861f143d983e304be288441c8b01059623cc21d81090d02019a1f1c72d106e2e0a133c02507fe100418e406780ce09b212fc25f04ce2c0416588f3087604241d943838fea00a437f85c903a600944cd899113660fdc6038383136600a401283f714621c0c512438397220bf2016c99b15fe1fcc6e38703154900965838ae50b92074c4d980250059076e39684a883a703440668701160e2b942d041c587060f8a0a3c3f917f500a64d981c50f8600a433c891a8053051c6b088771a52104c6b6887903b62c1c20083ff0e36324c22184cf1a621fe429b8bfb194e2c7c6618caf089212fc2e481c50f762e444488b79136600947228b030f861ddc3498ae315ba3b047af8f3300522b2455c8d770d0a1f046048e5111062bdc1fd8acd14b6074c65586b31d2e11f41868e4d17ed0fee25488f71d2e3ab467c847c8053076c583840107fe2fec2e481c50f762e444cd899111be26cc0128b030f661f143e18211170620e441b82fd0ce632ac63483fb160e100429f86e705ee0cec2c68ab3005212a42ea843b165e114c58043fb94f213c20edcae5038b2c0401289b30b92071406c80d701aa1c0401641c5838a076c2e48851157e00944d982110cfe301c1fd80d1019a1c042d043fb8fea266c5c88b93132211a417e88f30876042419941db83b611fc2d041db841e076c06880cd0e021e0c08081d483b717244d9820f0fea076c1ff84010639076e4cd8c47157e0db43c181d50b2614020e2cb0707fe100418e402d8fea2e445838abf06da266c45c83251322071446f8b83107220dc2a882fd0a7e32ac4ce8a5b0b8900961078419083e107420d83f707f60fe45838ae50f061bc401681db03aa2c0427a82f500722c0c0128c7a878f18b44cb861e86f727bc5d089ea828f051c39f8b070f8610041ff831c853f119c574427d8e0227920a3c9b31122084410785c90fa226944e389e507ee10041ff8bfb11b2051c3e2827d116e07f213ec8d90d461f144cd895d03362c043dc89910fa20bdc41c827d053e266c4c884690c1e2bfc5c88b9311be1bbc6ae8618853f10ec47981090cd20a7c4f58a2f11be188c29681bf0d99051e4f2840107fe2fec46c83f7134a1f444d988910422172451184c50b7a2c0420083ff17f623644cd83f7138e26943e882110b921fd41e3893d127e18744cd8991136611a45c88cab05fa16bc4cd8b0b028e0dec17b461d887623cc0848aeb0bba19a430e86df0da9288e3308a290f76288c2348b929447266c4c8843b021229345118b00949b0bdc58088f315d614b433488df13d620841ef82fc94531fd41e34a238876149c57549e593660db22dec8d9138e13145d2867f08020ffc38d87d10b922fec4b883f7136616f441c883705ee1fd46558a288b7b16f451e88de8b7b10041ff8bfb13360fdc4d988910422083c2e482091446289c57f8acb158a2ae46ae802d0e020c2c5ec82f712c616f43dd8add04fa187c315862d13c928f63fa8b90945314fc31149e58cd2248a4e3c9b301b2035c380836c938b0ec458049a596020b2c5814891912226941f68b06806b0ca419780348a0322fc2808618934b2b9444883ef07e20c72070c405081206aa014c0e100520bd2448cb0111220b2c58149a38a6a0c1a4c6c44b08ce))) (q (q (ReplayFast.packedGroup 6 0x2c4580427d91460c3a11bc9ad053903f643c80fc842f08bc3d9417b807638c20bacd21077d03f63a783be81530de4267405b95fe35dc34984ea80772c0c0bd8175071a03040548175071a03041a08175071a0304005851f02f605d41c680c1160600ec399852f0aaa1fcc5e887830d3208dc6b78881042e1bfc6ba818500b616444cd827d010208b442c88bd12ea15dc2ea879d135603f213ec063133616445eb86990fe61f3c399827d04f62284631800112ea15dc61d839505ee197433b87a90baa13a228fcd611ada21e444080c11ac235b4361853686832bfc6bb83410d2622046cc8d831ade2f443c140a9994e0de46e782371ade220429b8b85168635846b587930ff208a43f98733194e0de401282cb11de34a43f4851f04e202a43578469149628dc33e86568ff30e340608ca706f2373c11b88811ade14dc6b08063160d1e4e57f8d75102213aa361cbd10f05175656d891311d513a639989ab1b3a1e1456584e881fb164456480fc8aab05ec5838ae50f9e1ccc2e385d48a5f05ec3998b730eed13be148880482f705d41c680c11b42155411b8a251b9e0de419e8ca682eb2c0c1658175099e0304005817b09de2c0c1338d1689df1e0c6b7887911022d0c10b85371aea358403187330fe21a640128d1702ee303c0e887370a5e154433e8cb30e1a238433488310d8a130a1a0cd7715fe002c349887a859b164c31784a8846f002c6b78878842f35bc6c1834082f705d426780c10016345c6d08555144a21e46b78783045e2c5a0bac379194e05d40bd8b0302ea085c58385af15ca2c0c0318c231ac22bfc6bb869310ee21ec4408d991b0635b42098d29003105ee4ae817a842f16bc1bc8ca7017a345c117826704e209dc4bd8b7308d226cc57f87930a8a085c34c867d0f3a313c38686050d861b1435f876312ea08dc46f421d89de03c20bdcda10aaa02f4512824d043905d60bb8d1680770b345148a2f1452133c060800b059a288c0068da102f600ec0ba8d290a8234c42e387f91ade21e44408961168528be2aa84cf0182002c00688791ade05ec3c14a2986f2329c02e85d2944b35d457f800b10f621e44088d611ad9288e26780c10016003468b8dcf1ade21e44408b8502f61fa46b5451599ce232a1fac4d707e901e61a78078812b2dc404a882282f3114c0bc439380260e4a0dfc5150cf21c340df8c0494432cbc0d184f087b719e41ed43f59b7a0fd204acb01052a2f4a03fc07f012a0d3c5fe4a1f8042006c1148645010e20524c3cc83130d27be58389e589ba263a4ebc2e105a62592348c8a30d21271e4198c9e8d9f012402386ce89872ac4261485190a22c1a4dac5911336240a338caff0f3219c42c8877a934b02f454f49a3936610f2461c8c3160d26862e585bb042520c617b865d1061265e5838739114a22ca3f6ca991c8a1fb205fc3af017d25b60c3868c872b0b844c0819b0332062c5808aeb087e11a41ca442f95fe1fec33b842e92c3266c1b848538e9a214a4aec0c108260e342678d2913ae345a4a7c2cb03022632226c823089924f62dd8b7c8e0f27d438344a7811a129a2facacf0be924be16e8b0292371f943e78218921b033403c490595962afc17248ff8336066427848ed8212114c3ef89b48f331e640f38afe918f26cc1f289e883c307845b14891859602a2441c41f03a921461fb82348fcf3914581866f110a33bc5a447c1945614823dcc7f515c62b143dc442788b6109a3dcca5d13411ede29e8556809f045c02747b382ee08520bcc17908751e6e3fd892e8f27110c6498379194e02f42b447839a52209430b47718fbe1f546b08da10e9f14dc69046ff96860d046c18cf11ae91bc61138be48dab295420546cd8316066c3694429918e10a2359ccc30d091a8e41c8b348d03149c59742318462116424b466f91063914728465b8cee22a232bcac91b120b8a316c4430a3d18764508be88c2f34c468f405592ea16d402a4149828605240aa874f0cb509fe168827e8c0726cc1fb8b828abb1fbc2ae45dd88d2212a1b6c9ad06d917563f8894e8b932c0416b8bd28b8b020c42244d5962228cc26a45bd957e2294549457b82ee0354666863b15fd157e39686028ab3090c1278b10898726bc261455188d223ca2a3c2290431140645088ec89eb1c542ab44eb9b06366223ec7ef10022c4a1d0c67118fd0dc63fd83a086df000c1be43658e0227621a4cc4b06390a9e6b086930a190a0658080c30e3613d4143896c84e30b2c479426788ce0b2c4784211859623ca104c3bb1881054e3c98afe82a3237c68e8d7280cf13dc67b82fc806b2b9462340298b0e187c12c8904804b09c40148aff00ce009410885c90412099c06880cd006a2c1c2818235097222f4245897509421c9448381530fce2c0a01acb010a02228423e89070d321f5427b8b030dc2042401a84c515d6185c2938827105a1cec0a8403585960dbc1b88b07131e127c6318365069206ac01a82811345099e0128211160210f413384611605099e1088025160217243fa8b9104e22c1c0148aff00ce0a9c1728acb1336264417e88df106e099c5c181050cfe26bc470830b16061b8465281090faa149c275866b108e318a153c0670b921fd45c88271004a0a9a0a8c15105ed14064508975160211f4483869909ee1c9437d84a115622aa455685790ae6) (ReplayFast.packedGroup 6 0x10d254bc5bf0e5929861158af8837f29840df84e5119510be3a5842e91a72a5c4694a0781aa281a42cc3f51a551ace69488588843324c35940978fca3372010cc93194e108200fcaff049a007c010806d169a025a29ccc930a712c6e66382fc962f2c1c2818cdf06ae2c4e1aa8b468d67329c58f86b28c2707e4309844890b3345c4128858961715b45594af78d020bda269c18509a52bce0c380d9042506d64d681b495b70d441a98b46952b09443364421963e1082525cf09152906760ce882514952b4e3748a9288df20d42374389844e0e22237c46f05ed06766ba8d7f15fe194c0ce86a495a3133c3c14acf8b9a2d0a441c41b11052ad64378432955f16342e04495892a1ca22e0c5c1191522de4cd8c648b7f266c45085be87bb0f7417e46758cea09cc65b459f93e6167a0f1c8b703c52aa615681048cef19dc5ec419f95aa067a552c83b13692a6e3a789e0953306043d7495d934610ca177c80b0981001e1778631000d0dfe74f895d1a11065e1bc819706fd2a3e437843291373c1c54744c19d6a130231cc63911352a5631c8f1c95272e6444d4a8f97323c72447cea51d7521ee751888e90f33a8c75d487790ee21ea2aac55510f1002e0058878950721dc43c489f9eba227a438cf5d10e121be7ae886e94d33d7c44f4a0b9ebe21c24d1cf5f10dd24265728b06915f26cc50546a38d460bda1c7c15d071d0b3e00682ce8b6b27d44844595889616520d2c5b50349147e0668d1280d322bc03442658cca09921bbc51f06ed251634e89a287831d0c1e0493d8d3a25123a7c74f1605147e221851e9223286450d868e86ff0dfc68f48fb8c8222321c7c165071d19d658180188ca325d449e414f829e0ec22e4cb01052a17222c1ce3114c911d64888bc4814b029423a4567956224a446f88fa84cb19d432840df9b1a1e646c540238046008406f401d8036007406f40a381460992158c53f056111de2c1856708ed2936259848c8b032f642c0447b960e2afc23d45818b020bda525cd43136d291e3f68e8a88ab34c422a4a338c960bda4dccd7713722bfa517cab1104e2dba514c24b004a087a408c73f15ca1b5a3f4c7e9102207e23f4cd110fd1083e58383f7041d289618686fe8e9f36ac3a748eb9c7223aa4dccd111371288e6888d42921327cc29841b5941a35420d1c1b5034523ae35788ea9007204c6bc47af87ee200a0d1c1a30bed182e3058f330f5d19864d88660902b00946d040ef92122c02076c0ed01de2052508c8a51525283e57f8d750e72291a505c3f71a05281e1a683a71b011f3657f8d770d261f323a7cd4715ea1d3a4dec69317c126e66bf89b78d26194a4d5c4b509622c42226c79d119505ce009800f02e611324c6c39b1d811e4e3c98d610a6d1a0e71c868288470fb421147eb9c761faa3f9c2510fe6084a4b2c22d168d154e560855291bb033467d409795fe025c46e495d9602204c58140df81be2c0a490c113107d24564128d7d10312446412881891d71d3c7228e4c8e1f29e438740358b8e00d2182cb0108960c12277cb01065213ba471c469087d1df60bb8227043d0c16580832905220c1236ac2dd08ce1df2220c7e50f9e08521f2c2510fea084a092c3e508c20b2c092423f87da1102111c669155e293c63a41418daa2c02020c2f9008601040a04061844608fc03044438886347c6588b590c59233e06a8253042522d62508aa309111ff656584b9144d1c1651888df09ee15d40cd44b7896612dc57c46a59a86194c32e86138d261fe229ccca7163e15f222acd1f032e0de20b5c16b1b590e764f989fb0e19066e55888e683131a946a04053935e26c41ce8ad500a626b45078a111416281c5e689b30312283c5058104831323840c482e10336066423187050e16313c309871515fe1c4428188b10ff9062645a899b1606164457f850311621a3c4b28b01087a0b2c4338189119e14e422a47fd941a314a1cec39d05ba2c0a1cec39d08c22c0a1cec7fd067626b458389b3086e0e741aa8b46873b014c3fe89ad160e26cc2c78aff09720e723fec8e1136622d442587fc916b118458147fd940e26cc23187fd135a2c1c4d984b9090a0d541ab82bb08c22c0a029ca0f1416266c02948a3804a087a444cd210fcd0dae1b5892512420bf242cc62d1031214e11f825b11c520c63cc869480d316d403447f99aea2062393c66518f910663ff84191671194651887270ca11b0648885210d821c9c34a47e995fe35dc3498d7f03f10de61bc8d1f19622d646be47b381521e0a3c6cd17104a36ea3a9c8251a2103f643b80fc82eb15542cc8879168605d220ec46108390dfe054837e8e9f39a465a46ff9cd233d2361ce69111119be604866e8d5f30247294685969219ba341cb491ca511266cb84488cbb365c67f4413882635b22e6c4131add002e209800a818303046b64599818235ba2aac0c100150dde1bb86828a5f0ddc342451f86ee35aa221c4430b31133e22184ce86f30de42cc44e9821211a421f446d88da2c02214c915160d108e165898c87e70fcc21140bf859202fa1f3c9bd160d0f062e0842886db0db4583411d823a2c021dfcabf0f190eee11d83c0872b1d4c58340cf87ce26e203cc0cf00f10d062e68b0680a3034416b818700a10c3e45a885284630eec1184149936e0522016c9b1005904164cd81048163)) (q (ReplayFast.packedGroup 6 0x199e3398a310e22199a606c765172130260bb882b17b530165fd80309147089c0bb88a30869198633c8660980724f434d8b2097fb20e44964bcf9b5e2f3a460ca470a6614b42bf483d960e1d0c460883c97ef02bc475881a8743241c596869d16a5068e314856b0b1a068a15cca310741053e46f87df16020b2c55189ad029e2dbc3c482b885d71b0c1754bed8fca1f445ae4beb880624125f4c6e9152d1bd65838abf0af61bd25f3c9750aee057c0b0812a97cb0fb460e436586ca00643264be1963e324c65383f31a123914532495d8c7225725efc3f70a0611845944b33826e2cca4edc5770cd2276c1d94bdb844e05dc5ae4bd3968e08525b1c6450bd90806100818116c52f3e2398a9798de2a4c54b4bb59e2604947814ba18f3e04aa54fcb0108961a743fb8b37153e0fc45fd48ed8b5e2c041658aa112ea2404476839719b911d600e847496c70d7c54fca9f16012aee3208e9f13c22fe45f98daf10e3226c43845b992ea16e255ac639152f29a454b8ab490e31ba44384a8f8fa230ba32acabb0ca91ec644e87b090e318e443846f596020b4c2298b0702ee229437a883c94cf34b444e889f086621bc4bfc6e914d121c644f8a69151d1ec651f8871086621bc3d889378dd23c9a49acd47148638c23d2c9b3135a263a0c4cc6d0ffe062447085968ee71e7446f45fd926a2c0226ccce309e10f3633487df0b5e25d45588cdd09b22df448088df079a26cc20185970e5a29e45278a490d6a19cc333879f0f4a299a1e6c5af12ea24043ef8cdd11be2ac42bb8b0111422ed442a87110ce609dc3338757079a1a743cf84e918b10f363398b0112ea21542d78ba10fbe136421e87ff08d2017c47083cd0ee617f42a14935859623b60c0829f16c6260240dc9e105d51c1e58082770fee2cb22facc6f14d111f62d78b0105961f7c0af81610a5a1c5427a86290a7a17d4476894712fe25bc41987d716de2924516847d0e5e13c43838935126e206c4d44bc38a5a2f0a005c41300152f1e22a85cc8d8319943604bc38c5217da3fcca2300451afe35f8762804726dc3fc865c803b008c00e815a93332784407410d861a2db474f810c8f6f14b43db432593320c925decab1195613e2496ca0d12592eee06682128b7316e45d04bb98c5213d44a342c996020e9c1648c0c966b1f7c2518765188a0bda523c62716691fae3f58a46825716bc09547ed901e1fb25dac4e319712e1e7228a648f3f1e7c5c383e0829f10fc4258dcd029d239e12888e68c431f7c66e432795f20c9a0d1c1a30c412ece3fd85af116e26443e9ca790fa60bf2175cc19099a226448682eb086525765348a0b12b92ec679387b08d873a5c3614ba79446184a5b2c16302ca25d458d42eb98de0ba653489a2833b35840ce83d6800f0ba4175800689eb14b427a45bf82c2059c2df44558f6602a422a48719e5a21c2150cf2d05411ec679687b0952f3cac4384a0b9e56282a534cf2b054128fe7848f1690c73c1c43146af9c761aba486cf3314d1227e799889e90db3ccc436487b9b7e21ea361c6c310f51906320887a911736fc445488d8d86222a40fcdbf11191fb6361888c8dff1fb437f47538fda3a32186c30d1d191bd64d98438833b1d4c0ce42e38e660b8a372c629152d17b637285ec85230a4437a478988c22d9226dcabf09b50b3e00782ce834b1d0c0d24753832e1d4a3b5c185168e2fec1c9413b8096207c09d81b08e6b0d4c486409f956225d42bb87df0cd2120439a876b0f1228fc2968b2d013e26a2455c7d5165a23f439242a387ee0a8a240cab11156323200fc7df12ea007a0cdc827033505be0b78025090113b62768cbe803f15dc1ef86d109f1006e00d801e8cb3320c32c4ba39bb62172570cc310545239e3368b2c86e314fc1b843898592114c1c48c4b15c10c0618088e689eb14f427a42db850e0b6a5d0c5271309065e0cb8ad085470b2c1514b99983a3c0a5c7c52d0abd0ae615c82fc970b2c1c4d68c1e8a9f11a4233854e90cb324c6538b1f0a5d11ee58384a30a1211ea145cb07157e26b455088a50515051e2698213028e10da16dc34b05b513d6314886509e92c862848b2096fb15dc6654b779872084a526c7df0cd213b211bcb07154608da50ecbf3101d1e2e3398a1c851b0adc146868e86cb036406b836485b32bfc2c4878b05b10b8e564867d0fe20b8a248c49114992dc62d885ad1399027e2b5809e96db355c4474a53804a23ba3ccc79914a52da657f87490eed20ae1138025105526464cd899096cb11a46554b639366165a5adcacb0c052d5e1ff840116ad09be137872c96b3345c6b086b30a5e3124653409d9352027459b4b57968e2d4e5fd89c894731f943ea8b5c946b1cb451c8a3495e716b43ea8cdc953f0fbc60e424b84962bca530cbfb153d28d651a872c89c313841d3839e8d4b04e4423438b837a2cca0fdc22114c1022e04581fb071602da217c42f15fd0f5e6b08d17088635a41eb86a4885b060421646a59ac22094352447188e213025a8c37d0ca5253e1f6894e969b0b2c46b4b4995fe35dc34986b31ab11ede31487150f6d0a46580844b05960a441948308968320e45c1426b95fe1fec33e85430a7a09aa590cb2105ed2cde34c869d042501e603c8b4719bd2cd62c385a296530b741ab835505752c8e54a879c964320e42a94b1d849a) (ReplayFast.packedGroup 6 0x74400f84c50b8e1fd434c899b004a1e7c0c8867503a21a643cf899b0f721fd43ce8b010cd213142e3830b0ba62f642a084f1133a1d5437c8a730e2e163446f82fd05ee20dc15f882111ee088c3ec82c31099064638083b704e2164c5df85c317b2242c443402796022c1c0e8801f16060b2c10380830b8e1fd434c87cf004e238c2748aeb03221b9c2ef899c804f19d40e88b011606007c1038905059a266c34c87f50f3a0b2c2e3830b0ba6009c2a08c6d0eaa1be43cf858d11be0bf44708ca2859b0b340c289ee859b19d40e886990fea1e743cf820716022c1c00f8b0305961314041899b120a19a43ff8b0f17b2298a138c33b076e164c2e18bd91bad020e01283bd045e011c65282710106011c16585d3062e03ba041c70101060b341db4207803e32dc5808b0300ba125208dcb07058e02f41de83f70596118434c840b0d1a0aec6e682e5089e11143e78669040e020c36784b50962046c0784495960e08b4380827b002e318a1c7c6990e661fc415c849480bb01742e942b19a2e245200fc675160e0744334801f0806131445081c919ce120461d82f714f21fd447f401f96062c0400f846904e2074416588a10cd21a6455888e309d216540c8882d19ce29e20cdc6990fea1e7426288df14f228bc15884f0803f07445818b010d322ac4583819b07ee0a8c0a0801e833707443fa8675093626cc6558b070cd2100c0e884c511421a640cd8b07093619d44d98cab0cd2100c0e888a10f9e1a641c78b7319ce123a0cdc5c7133607a43b084f70aea1be40cd82b0893722840e887f519ce19d40e8869907c22ac45808b03114232943e78c55091d125633e8656891f0bf453c8a20871f2c1c0e88aff0cea2c0415c84c50f9e2ac4334838f0d321fc439b879d05fa237c2408403105a056417b83091b4d115e1e2845709290c265c688e285d72bfc3f8867d15922c0c1658ca50aa226cc07f8d930c6d0b3616680f08467228467341e98e2a1c220edcd7715fe13e44db406f823201ba0e8ce31160200ec33a8b0703a20ffc20081e903b62bfc1198ca70f6634a45e38b430e36085c4128d171afa35dc27c87e90d0a36844dc868307ee0fb43748f131e063b0458188131d2e0bac7228a6483b72c1c0e883f70cfa07a41ff840113660ae465b82331592301c2c881da846725945a941e98cea07a458381d107fe100438d821703d60fdc1f68f031c62368433a8d291a2e0e3441286170b9a2d0c5808e81007634843748f131d82203c45081ed1d2e206a0f4cb0703a226cc1f68ab103e20ae465b833d0b22076a0e8cb01160e07a40e88aff05ca2c0c1198ca710260b2c74b82351e2619d44128e31007636847608d29194a345c1c687830b9a2d0c69086850dd20c2422585c9183a061424d43099e0635f44dc868305d63914532423385960ef405e822d049a2c344be89c9123608cc25b869d168e0a1c184830700922baa037c043065e01ba174c251123507460f48cb705ca07445e48187030a27ba0f4cabd0cea2c0458188a11d0238c46d08ec1194a07ac2718675157a2c1c5818b01194a345c1c6878303d638c401d8da11a5217345a18d210d0a2bfc40982cb101e3a04760886712be123c789845b08ca39140f48a431d2e351c05789e11832133432986e914ca0ba2271c1ed1e06203c01d8da11a52329468b838d0f0617345a18d210d0a23ac47d8bf910261ba474b89e118322a4c4868433134629a444d8bf31d3e34247228a64803f228400f41ed956219d468b838d0f062bfc4128d291372194c6be8d8b1b1a037c65387a7017a09342bb8c550fbe293417e8c3d165907ae6bb84e315fd07a60f481eb03da2eac1484abd8cea0ae44924a9f8dd229a2271c4e309f121e629e85428e630aa4398437f9d0223ac5328e8110f20dfa54bcd7d0ff10bae512899905d5198e58382290cc6263a294cc830a5108d658383f7046928d629f84f0932b2c1c24f85648cef26540a8424993362bfc12483710ced195e4fc865693272bfc2c48c390425196632c82f6930b2b0c1f1467795fe2e2433b83e285d3342444c8e9f121a2fcc2198d2d05d1251634e8760924b1cdc3fd899b11422b2453181e313521e7240dc68517ed1e864468a251035156e4cd87610b0e1924289891d04b224942ad85a30e1a19e456a4173845e05dc4c98173042a0fbc38d466395b6085227cc7b31a52345c4128d7d19f9138e19e8ca688f73064214cbf9152d0f3674f8879179d0cde4078ac683532c1c5518b84813f027c4ba88a1160e2a9c191857709c62c1c45089750aee16bc25185b914f204ac5f8847b085219cc331875715b22b7c51a8694813f0f345818be700d32c0416583370fbe22844ba85771562315437d8669064631c427c8a790ce61a543d0806908d20a9452e8a5b0a42293c1ef894500bd01a64ba88a115620c8c58082cb066e315453c857709f219a463886730d2a1d5c04f8aff157a1bec24087df00d22c041658577021227044e58bbc80d30f7c0d489a911ea01a204fc5b91142027a19bc8a112ea15dc58081770aa22cf46098bed0b76070a0d4c24d114225d434c869d153e2cdc2d78b5d177603444c281a915621c9451887010d6a0c8c3398337162a122a1e6c8a11602266c2d78855148e18841e6844b07da136c15287f70f3e314a609c577160209dc58489b31779))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec06183b70b26144c56a89a90b4601ec39641ed83da0ffc143800911aa10fc188880483db2d1c58082cb087610e4380803d0ba60c5c18141e796022c0c092801f11722afc4d682bf012a112c16583ed0fee30744af8ce704e1025611b809482f7290c53281ea812b2bfc19e81e71e262c040bd8da10cea34a40038d17071a209430b8acf1a42329c0ed866f0dd22c0c4098ec11c621a0c04a844b1e06088c0f540959b4219d469480071a2e0e344128617159e348465381db003e06a43a18e310d0626b41ca8adf15b2079c55f8c67117207b478980c516062c040bd866f0dd219a41658813077a3b0411181eb1e060a5404a8249030e19d434e801f13362afc45c8b01077a0a5441184870186081c38a879d05d22cba124c487018610ec345844107ca14cc2ad89d1135220e45ca42239c62076c7228a64840f0d1453141ed83ce3c4c06280071606368433a8d291a2e0e344128617159e348465381db1602007c0bd866f0dd2204c7608e310d0607b42258f0303d6391453241ed9b4234a468b838d104a185c5678d211c621a0c55f88b91e2626b437482cb10263b0421f878903da0b2c1de88c919ce13d446541ed9e0607ac7228a6483cf2c0c33a8b010596118426981ed07f21c6c092801f135a19a455188b9157e266c0f381090b2a063c21883b119820f944fb8a0110f224b20f3c01f135a0e540d48adf15b219d400f80070a362a8c3348b0303da2afc58082cb160a1a7423084d307f21c6c45c899b040e2c041658b050d3a266c00f8abf1172049457f8839141a079a103cc8315aa14fc10382510a8d081e3c886f909e2231c1468a7883db11845808125003e26b455182cb0cea102c0a0884b031e0ec466089f713fa280435d88b913361c5429841eb9d2e28944cc86c308f5063e4d68a03076105ce52487170da5001e0bb8b0108a6031458183a90dc208440b98217000e09445e440079602007c33a817708a626b423486550b962a8c023822f077a07ac038818f0cd21c6417f883316de088c3eb82bd145a28ac35c86cb0d920e743b0850b000e18c4491875d12de17e20f5cb01077a0a020c8ca6504b903163348b011606204c00f817b1c8a22144568aa71b423b0433a86e9135a0b3478184e71c62064414e8249018a114c1628a2d145607ac0f68f13088e16cc50186eb0caa1aec2ae8ad909fa29e440e8206818b092400f8aa7135a064414e82cd1c623c0c3748b011606204c0bd8e45110a031433a88ad1b423b041358249003e2a9c4d682cd0cd2139c5808b03059619d4456804702ee15445e482510ec215d448b830084d707ac0f68f1319ce079a0f6c6751a52345c1c68783159e3484521825d03da299212ece811a8e09d20f3c01f135a2a9c33484e70cea29e428d8b01059611842058b0509a60fe420d841f168e1c6c19d825d135a2a9c334867317ea28c434a882703ce19642ce8a3484bb0bf43ce82511106246c2c9899b07be20e4287424983220b3400f89ad0cd22a9c580869b04ba114c08482c50542130c223824884bb1a6c34e82cd003e146c3348b0116060b2c3fb8b051e260a8435c825d07822b9a12ec01f16020b2c49e865517521a6c4d68669115a2a9c10b86b90d6e030c06384c318ea27b42cb825d106614f456c88051a3a09aa150c01f154e26b40c8829d059a38c478186e916022c0c409817b1c8a221406286751d0236847608d291a2e0e343c18acf03d634845218d4705421a4c3294191859a007c4d686690a362c0458182e50752064408483ef07822c3c57343ef8986007c55384e70a3629e42cb86d30a462b9c641856f15650646580801f16060ea417282cd135a2a9c33480c5115a01ec3ef819087bf2a9c02682f7190617042b784ec80f72c04165801f0cea0d8c5fa879f106611a4471880508760ffc200848309a22d1c38d807a875305dc1d48ca485cb0b3400f851b0cd21a6c172810909862b9c641856f15650b9634e8b0116060b2c3fb83ff0802316a166c01f135a2c045818125059a2afc63342cd960605cc00f851b0cd222b41668b031602112c165869d0fee0fc41f7871b04520852166c78f090225d44ed89dd14f22c3c1e082f685873a0442e888f183216dc62f8a6684e3061433a8b0105960a941f6801f0ec20944138871b04520862150ca6504eb1fb46848429101e277a138c44b05960a240e88311100909ae198855684bf2dbc517883315aa0bdc57e848715ad0926641850a846b261c17b42078aea23a20e8c009051209fa062c01f160219d45818aff132e2a9c57f87390e6e19a406287fb03a219a457f87fb154e26b433e879d09ce259a0e8c2cb024a153c4af40c585962bfc41a869b135221ac41381d1024a118406241d195fe2b042ca893d04d5031634e869b018906464ba87a90e49046e2648027949628fc44e82a110da10cc49b860a803f07443fa85c7003e2c1c5808027046a0fdc57f87331606046c13a859105ca1bb412484ba804f2c1c0e88b01003e2c0c2628025077a1a643e78669040e266c041802713660fb40c8825f06a60edc1388593159627cc3aa88b513d21b9c1d88833090e2cba12fc469160e0ffc1f689b3133619d40e886990fea1e7458086690f9e13142e38701168e0c2c2e98ae917b215041ef85b50eaa1be44f5858d04be0bf20c8cb07004e0fb44d98675040e) (ReplayFast.packedGroup 6 0x2c1c0668aa3135a2afc58082cb117206a456f8ad90e821d743ac875b02d2033411b8aff051a06a45838abf135a2a8c41e8bdb049a1d6c3ab87590eba2b6456f88b9135a2afc333816d0d3a26a461e83471342000441c8bfb18d62e0c32185f70be614b449c853082db199c3a08ad915be22e44d68abf0f52097c3d4866711722a8c4d68abf0c8627a44f6836b149205b412c863f0c7a0aca0b6c2fd02da208403a8af684bf071c2fb85f30a4e24fc49c86a317fa320a0b4c25f0b5e266c0c0846708762ce45e183b1198205a432188391669071e6a68955129620e44968b60819b2c1c06685af1172266c52384a316021b6c092844b157e0b2c3ef8bb9038e0f2449e89a9057e20e43c582fc838f03342d78b071172266c5238b010db60b2c3ef844b024a2ee455f81c704ea0334580844b13660c243cf826a838f0afc13882fc819b2c1c45c80cd135a071a066cb07117209d458086db024a112c55f82cb15be2b640d48a7b0eba1ce43ac8c6715fe093414c8b370fee033459342998b5e254c36386070c4e18145d2870e851b2c1c39f81a884eb10b4580427183521d5c333426b960e2c0445c86db089604942d7899b148e2c0416587df17720bf45838abf135a319a12fcb071172097c55f81a9135a1d743ac87570eb60d0456f8ad90cce2a8c4d685af1336291c2518abf16020b2c23e8bd5105e237c52a8a4912a60dac566425f960e027c12f8b07157e26b414c425f95fe0926580842d11d905c65348e9f02e206d211ac6770c1108b6687822c845f39143a741c988e60722116ca2519de1bfa112c88b15ea2232111c4650629085e69482b08337282c5d8819a833f23ac53289e11a12306474f819e840f10f421d82d70e0107b66d78e971d3d067e5f9819e839322646d781c883cf391468541db88021c820e6cae30649067e2668d2d0c72067a0e4cc6f033f24340cf41b590da182c219419f94d2066e4d18432831f266c0c7418b9a1e1fac6778d0883132d1c2cd404d933601320b4c531125a27c2026c5af0c39001e02682b9000d018e6dc8b06809b19d40038924805334b40b44007960200a433a8063009a2c0c4bd800715fe08bc0658177043e09445b98db51366020c4e38ab10d322dbc3ce88a10e09018e580800716060b7433a80290d32013403182a507da30744508187030a13ec404818a80c701345818063031200a20c5c7f50f3a1e7c28a4189800e0b7433a818b133606220c5c7cf0d32058c0c5418983921a643fa879d156219a416e84f7033622c41ab835514c614445a3858705fa100c0f88a090311066e4508ce714c60bf456584030909063e34c87f50f3a19a43e788a119ce062c5318beb05f9062e0b388fd0f3e066c4d984e880c7018c01441758d321fd4226404d960e018c014c00718a23a5c0148b07000e061c0c284fb0cea2bfc5818bdf1e26368469480cb042e345c1c688250c2e2b3c6908175160238c440980bf009a1a146538f0303b61ba4341818b15fe001c0658b0300522c1c0c3818509f62c0416e83af073e0f2c0fa897d031e079c38085c50722073428b418b9d02203c6a3864113c211cc44c890d0866268c5348c6f1b5e3a7c6848e4514c905a6374895c827f21c45da8a6680532bfc19e8029160101360c28187075e0b7406583ed03ea115c4af84fb12fa116c1cf86330c0100a60038c51135a22e455f8b030052001c06583af057e06140c3869d13360b7410b804d089629640cf83ed09f6081c1cf404d935a22e455f8b030052001c06583af057e06140c3869d1546085c334899b05ba146c52c8a7902d213ec1cf813f0212081c380833b036a001c06586750a7e13c4128891b165e01340c588df04bd06d617b85130b260204422413f836a2c54261813f03d9067e4d68aa313360b7455f88b90a361bac41e895704fa067c11a8a6315ae1e242438407087d081e33a8a79000e0ebc16e80cb087e0c24189876106060944024891b165d079e21f849108b6089424b8b10831f10c42488722805300a400388670cd226b4551899b05ba2afc45c86750a361a742738a5914f205a44e5818f076227dc35d4029800e2afc4d68aa313360b7445c80cb0d1a2c141f283e70762256c56c8adf140200a40a841699336001c375883d12ae09f40cf856711be042412f40c58d361a5c573401f936609da003c01f1022001a04aca790ec21aec128876880f718c41ee4007996e007c55f88b9000e2c04062809516060b2c33a89ad00f602f402e822d13922c34380869d030a2d1c3f284dd050e0b1c1568b83186a28c44cd8903141a1854247407b803e079c5518095157e001c28d88b9160203143348b030596266c03d81090b2a330410381e7003e001c4d680c51606025403d810911f22c0455183b113362afc33a851b117219a419d80c3076e164c28986491206167c56a89a905ee28044ff85a302d214fc38582590db9081e1038b470446003c62d4223818a2c040038b03012a079c03d8b4717920944165868d003e26b408488f90cd219d428d870118da05a434d81b4840f20cc00083ff00120ab4082892d13520bdc38a81ed8d9a067a0dacaaf15cd05a632a899b135a2a8c55f851b11721e742ad8761036a1f8456c8587107214cc0b4852880f7007c58082cb077a07b400f89ad11722afc58082cb13960afc4cd8aa30a36)) (q (ReplayFast.packedGroup 6 0x69e6b088250c2506966b080a901821ecc29b8d291a2e20946be8ba6834709443f8821882f3023411d84ad035d047e46f8b83107224ac3ea811e813f2c0416981db013d034e450897503420634069872482672bfc3f8867d15921d1c5818b0105a6068446f81a308a605e44d989af1266217c099870d0e2210720d1c1a111be22844ba8aff15921d1c3ea869917c6047c4d988e11b221a043888724834322844ba818f82c6059458d417991be2c04169818d17060d8c65587891076217c59583ff09a2357c0bc4173901e3a0472286e903160cdc0e48e971d3d053e0b9818c828b2bfc56487470eee16b40ac899b02e60dc446f88e116822fba069cacb126103361f684bc813f2c043e580d280d30064581404595fe237c17e8425008900360068b02808b21243fe8c88801b2c04066800d008a01a4389846b112d01a62d785770fbe033458089751142070c034809f129e2ac419185fc80d31f7c5be85350aee25d40e188a1019a003458082cb1336225c4b8834d1b460dd40a287a5132a298c2b380690f122ce20a2c8df019a003458082cb157e26b455186d707621d5c4e58667031901160a280450ae2245c4ba88a10df50516022800d019a2c0416581cd1022131403185bb029e1f444ba85b900b203e40a28a2f05ed053e45d8476808b01140a78b0104ce027a022cb01029e114c2dd87d1001a03341658891034203340a78b011122114c2dd87d1001a0b2c0d1869d175a0f2449e843b0f1230243df8159172623640fe899b11be0bf433f86ef107201143fe8005031e152a0d1c0cd0b761f44006814f16022244165802502ee089c4bd82771812154445186f31366056465582510eb61d7c46f82fd031a2e4c4f48005159619fc02282b70c8a22840eb864883432bfc57787470cfa2b243e487330fe22a3c3c083c9127a20e43b7418f8c8a075a0a7c14f0032027a0a7c00d019a2c0416588970ca200641d3853516aa063a006c00d029e06840bb8b3d0e26352c2d8825113210686006814f02ba05940b182e315fe2e6c60481738fea26420b6c251116e2bfa0a7c14f001a2c04133809e82b316b451e414f801a053c59e814f001a2c04066826711220b2c3e187c50f7609dc2a88c09136618da0a7c00d1602033444882cb0b5e09dc2a888a3136632ac1288b91031a2b2c53b88c5007e03bc1988d06829705940b1872d1af505164d789b111c21cec5ec8144825705845c7411f831a2e0c388883915ed034658082cb087e241403ac789031900360668b01001a16bc4cd8a4701a200342d7899b148e053c334812b0fbe033458082cb00c601d408485330a4e14b446f89c506f61d7c3b388d90cce0bf441089a90cc20bda03ac0cd0256053c00685af1336291c65b885100d22c0416586690fbe10e421d878900ea05842968b2d1772068c2af86970d3620cc49f86a281a3027c5588621129e17f203ac2fd080501a624f86690fbe1a740c381850f52137446288df18562b2c5c1833b031a20e433987110cce1a043ab89e2801b03343ef8069029e19a409587df019a2c0400681090a6614d4293852d02d201d456588c501a200c203ac0cd160201d41ff840117f600c4380873507262bfc2c9867d15de2dda03acb010596033434688a1086e263c636878906a206341ae816d067e01d458080cd131e0d440b68ca9049a05640d38c2d034a211c1e783b5051e0d6c0a5811f05f1056610f802516b901d60e38aff0cfa192c2c0400d819a127c0a7866902561f7c580815915960efc55c8ac9158a2efc46288a107fe100457f800d030e0344018824d19762d4c1d082070a6a2cdc0d08d5b15ba11a40b98b2f03b219fc1ea80750b2622bc48e851080d301a42bb89750b5e070a0d2c46516020b2c61681fb076a0c1a0b6cc0513dd05a60c38431030a27920acc0cd16020b2c4e587df02b210e421d83ff080211a43c4816908ce033420083ff17f611a458087df0ae205b439a87010062189c2d784ca82db2bfc33e838f132505a60c68b2d07421a5c34d8aff0cfa2f5c5194159819a127c0c3818509ba30ac39a8cb680c72c041f68be515b6018a0a7cad9019a2a0453f8a6f02562c0416581a50352033458082cb025629bc53f8a8115b206944e5851b157e19a43ef8169046e1f7c09586690a3605a455f80cd16020b2c4e5815902be058c15c8789029e2bfc21d83ff0e6a2d1a0acc0cd16020b2c4e5851b15022afc334812b0fbe08e456c8adf15ca29fc55f8b0105961cd40b6869d02b21ea40e3415996020b2c4e58187030a2d1c38084dd050e23541568159087d08e657f82d90cfa2f5c6038c0319b108de25185af1336291c11b899b0b5e128c33487df02c211f44608181053d08de46f818d170619cc6558711107224f43408c768353027c0c08450834b146c55f86690fbe2c0408483b10a6628ac51685270a5a237c3c387a304b608e427f81a50d0d05b621c89c901a21c020b4c0cd14fe2afc58082cb07da112c3de88670e0e1e240e38975057e25c417e415986222e0c3218946825703343ef8b01059626cc53e8981013e19a4482898f06a60d4415d8b4708721ffc2998bcd0a6a149c4708bd715fe32a409588d9020a16343ab88370952199c396412b8ad62c04232866911b2041439e875f0eae20dc5ae81590cce04ac0fd8833175d033658389ad072a) (ReplayFast.packedGroup 6 0x26a469b883914ba249c5c1401f81d22c0c0fb895101aa0b845ff8975019e2c0400f803105f633b40fd401f904a00340678a3901d22c0c0fb88df12a2358464984cf01822b4429b8b01102634a417080d512ea203c7408e45003e1a6434d8b371b421c4c6678be50d1a094407e8d211a2e35d47818f13110a18b471886b30ff224d453288fb1a120cdc0e681cf12ae25041e180dd15422afc4a48959041e0b84413843b16fe11a42f580f8841f1aa42a48ccf15fd007e0748b0303ee237c4a8895705c225d40678b01003e0f4c06a897515421a8462a872510ea15ec0ec87d2803f03340eb816702e6017c00f87d2840f0b8458180cf0d1a035458087130c76154457f874715922cec17541fd94722cb20fdc8df0d1a10ec3c4872503ae29ac0c64133960603545808713054618ec09941cd901e3a0437481d70392037c5d1417392d22ba44d98788819f05dc0748185030e13ec0c08b03019e255c02c895112b225d41e980d50d3a2c041708901038e237c0e68aa118aa26b455f87250fa631c41b1879f0f1213a430181730e01073606681cd1e0600346b0882519262b4468b8d290c5a288c26780c10a6e184c2aa84bf0fce39145808b031026203c74086e90ff61fd457f8d771b422c5c34986b313722f1449a8f13031634ac47d833710ba07220e6c1d702ce1e7c0e687d314ba296c33687dd09d2043c29083a50e0107361b1879f0e22073462c41f782ba06820ecc71106c607341f041d78e4a2c6c2508d91106e2d6c24441cd87d213c427485410e020c7c46e84d0838f2c8c0534173907623745b340cf830205dc34e80e912ea05cc4528aa10646315453c80cf0cfa1fec41a86bb0f3a23fc52e8a5b0e4a1f4c43f8265149e1482067c2e101d205dc34e8185030e13ec0c08b03021605cc4ba8aa1114a0c8c2d78c5514f226b40e38aff12ae0f0c0e987250fa6033c638879f14921c043018a5d039a12a42c988f50749074e5c88a95014d0736452862b159a148446982830bae2cba0b9c975163e329c0bb8181104a34a468b869d001a3584649895712b2016448081cb15fe35dc349850d01d206140c384fb019a3c0c0b941cb8b2219f43fd85bf095230041e38a790ec22ecc37288df14ba296c5cf858a838f00346b08177030220946498d171a52329c58f8185030e13ec0748ac910122afc57f8d771e061a4c2868173901e00346b08177030220946498ad11a2e34a43168a23099e030429b86130aaa12fc6538b1f07e619bc740822f11f6061c0c2820f1e2605cc58141b38dd226b44ae40cf819e059c3c48dcd0fa5033e17e818d019e07c2074c10b160200340748b03140e05dc0c3869d030a0d343d2849f074e368c170839f133625044ac8951148e04ac0d985930b220e4c57f82f5082e23540e982bf10760c6453c8b831b9a28c429883b3000614b43358b628367291c14b85a30c521cb43e98789021210fa095ca4707ee1c0415f83930b2619242d1862b0c521cb43e98cab1492293c52e852081d32c0c58080e907fe10045bc8951129225641fb834d0f4a368c1708a07148e0f945c882bf11be0bf43018cab0f120a142a88b390fa626a437b8c8081d325245808b03140e26244ac810b01d221d44c88ab716060d343d28da30255064646f8a2719a22942095c2e118da0b84075868d195503ae346818c81d3255c06e40a782be04aa047c2171ab101c654287fe80d72c0c038806b014e2c02035c0071ac22c042298d17071a03042258f031c6200ec2278813059606140848071160e0a2c62888ad1d8236845508229135a1ba402f892903962aac56f8ad916ba134c5e485cb194e3c4c128863506f2064429b8d210d0a09740478a8b038e09cc12a8a0f03662dfc4198e4514ca0f5c32980eb00d603a444941cb960e22b455083e6838f06a45c341b3994e0de457f8a0f0366194c3ca8a41046906ce7228a64832336846b08d17071a03041bc85371a423914521408f957e2c1a038cb07030a001c1458c5100e210ac5e4808f045208540e38f031b4235842338d2908262d7465387b30a6e348407e8693115a11a42308109036635dc4d386530cde1ba47898ec11c8a36ac0c88b00838f04e420681b6832338c4409819083670944583833f116619f40e5874d108e338433585430a7e2b9a047c28b1b42001c6b084671a52104c114818500e22d7465387b30a6e348407e846918a22c1c2308bc904a210ac37489ad1e262dac7608aff1aea2b0c33e89a718ce39143f38b0117320732038c0071ac2119c694841308c21ba458389ad1e262dac2348185051631447608da1002e003c009822903ae2c1c23089ad16d611a40c28007051622b45508229067a19540e38ac315f622cc3fd867d18ce2aac56c877518d210e45e485cb146228ac5168071037a01ec0d9861f01c62cfc04741c7851636840038d6108ce34a4209833d194e1ecc29b8d2101fa061462884610d261ba47898ec1001e004c6bb89a70ca619bc0e388231e062c0471888130d0609747228a6483af2bfc6ba8ac30cfa319c5ae8bc916f6329c1288f030f6614dc07e89a71c8a34843f381cd960238c44098a430a86097429e8b5114c9071e5b581850871029e16581850875022604480a6835f2c04718881300762212035c1f7066a01aa0d4c3791a52209454b404f817a013a01bc0df006d))) (q (q (ReplayFast.packedGroup 6 0x20943168a230c2612fc3f380af01f21f54483869909ee2f94781812d001a35844128c9315a234a468b862d1446133c06085370c262c0458188131d022b2455f8aff1aee1a4c3598d591c620dfc091412d92ea1c9458d86fb02ca15b40c888e11386053207cc0e9101e007c74b8e45001a3584034882519262b446948d170c5a288c26780c10a6e184c7408da100461d3c4f08555097e1f9c0578b0300b23c4c06786e916020b845f28f0308e6226407c80d5131a329c60c8b1f07ea31bc0c5817081f3016478980e9101e007c74b8e45001a3584034882519262b446948d170c5a288c26780c10a6e184c7408da100461d3c4f08555097e1f9c0578b0105c2033c5f28f0316060d5c014870118da25a427d88130a0e15141288123157e26b455082b5157e255c4a08959129217ac16a80f88247203c37481c91d3e34242c140c99c8a033c170800d00d22c0c00f835700521c0463689691ac2324c26780c115a214dc58088131a5201647898e9701d2203c74086e9146e32ac4d68be51b6a3c0c68b83330c5a3684511861301fa008c49a87e711f627840e48e9f1a122994718404592ea2c0427b8b1b0df6059441b856d1a0e23841988293063e2b242348aff049a0112014c06905c203a4067801f01b215141f28b0100b20d640148469054a29746368a5b167226cc02f85af19ba2d940c6859711be2ae45568763159a213c29a86ad0d7a1362014c0e9003e01a406c8359025a00a434c879f026100a638980e900d2033c68b8123104a2c7c6948e971d0200346b08c931b42333c0148ca7028900a60748e81003e3a5c407800d1ac2324c26780c100d22b4429b8555019e20946948d170c5a288c30984bf0fce02bc72281231b4226dc3a789e116062c7c6678ca707ea062c0f684cd1d3e04b406c854507ca0c2c02c8f1306b2130469681b3019232ac15f872d0052120c4b4812f0dde16bc4ce40299e2600a20a2c859101504c65798b6502e904be36881a1037d04b6074880f003e3a5c722800d1ac2324c26780c100d22b4429b81230d262b246bb89a703f23a0458080cf06aa0d5c06c83e509b604b43598d590e9e27842aa84bf0fce02bc7818abf1606204c02c8f130dd238c45328d091d3e0722096c2cf0de2150434c854309e227ec50486c50d7d048e067806901b20f9457f8591159219f43bd801f06b203a44668777061601641708545024601a4067854515fe19f456483e500b2007c1ac80e905c226cc1f680c908d22ce402f85af19ba2d94465412392d231b459d854310d203243898541136207bc42187650a6a09bc26540c98a86212429e8b6511bd01a600f8359019e03a406489b307da178406c85451606006414f824b00be2bfc46680690b5e3372085c21500322c0a064c9d9160501a64ba8b1a80b3033c170868d1605007e0678b0100d2016400f83f708be10f200fc06900b2007c06782e116022f9458181f508ca2bfc21e8b391592164433e89b3180e017c39684a880d32c0c5808445019e0b8422d843a80b3033c58082e100b22c0c08580690192088460883ad0305032610f8243075a060c0914069825a2bfc564801f00d21ddc0858b0300b2033c58082e113660fdc09783ad015616b40ac87470e8a1eb459d80c90aa2047a097c39f028a0f2c6088214825b01a457f867d1592042c5818059019e2c041708c6d1b6204bc06782e1160631b457f8ac90eee2c041d6812d167602aa097c39f03c60f2c4548c110156048a096c2e10d19048e5888723024501a602c80cf160201a406783ff08022de409682e107fe10045bc80591602088460883ad073e0f2c581412d842a0064581406996060b8400c86d5048a1c8c1d683cb02160e7a02cc0cf05c201646ba8069025a00346b08c93099e030400f8ca7163e065c29b85550f6a269c0fc84bf01d2203c74086e9044e345c4328d590cde04bc07488a51542073c1f689750646081c581412f819a0abc7818e971e2602bc5818e4500321d3c6d089e1178a062c74f81c8825b083c4c08b0280d300346b08c93099e030400f8ca7163e065c29b85550f6a01646ba89a703f212fc57f8493026204bc09680cf01d2203c74082e11a522c0c210867d0ff6356472287e70e9e23ec0b982271a2e2094286818b066e06c4217851d033203a402c8aff001a1ed46b08c93003e329c58f81971aea269c2108d59101e133c060853703f2155425f87e71d0239143a788fb02e6089c4128d291a2e1434581818b066e06c455087fb0b222b2433e877b03fe033c1f683ff080211fc5bc897500d10666636848d0a8626ac0cc8b20841f0ffc2008b79042a006458142078fca029c2fe41cf85c2260458141b19c8a2c0c0748e810316203c37480cd055e3c0c74b8f131d3e07220b9c01f0926033c0b982af08ba0ffc2008b79028a08520b9c0cf16d2042c10a4059801a124c00f80cf01d22c0417084b303ca0164550848d135a22941f683ff08022de44ba8323160601a410a81b102b219ac63882c503f501a61f288a5064631543f2822700d22afc2498131025e04b45c88b2d0b5226a43488827123213545bf4069963605cc2bf401f819e007c03488ce80b3124c2598488803f0b8407480d512ea033c581895712b207dc00f868d040e241c0fe8a3900b214b466782130d36070c2f88aff04a215b4564867d11c2) (ReplayFast.packedGroup 6 0x71c2e74045960200a458188131a52008c02a8177008a38c202ac03116062c04169802317ca01546d1898907fe10045bc85a50b5e22846738b9101d61e2459c805e80ab2c04169800d00522c0c34688131a1200c46948023194e2c7c64981971ac201b41ff840116f238c402288f30e261e240ac8055031a2b2457f8d770d2610844d38d591c8a2992036cb0100522c0c4098d29004636d40228e3080ab22845b24045801a209468b8d6117c100c6580800d00522c0c4098d2900462c7c6498ca7136626b44c48db51d02345c41282c11c8a00c46848a651c6100c60068029160226cc6da88251926008c58f8d29194e345c16081a5135a2624740801f1c8a1d3c19b8031140a20dc4078d610152065c2cc85370aaa12fc33788fb04fa26c439582f70ada014c78986e905a625d45d0869d1d2e2f94022405196020b4c0668b1317c9011674f8f03039100c6407800d0046329c0148b01136636d40d28d6101522c7c64981970b3214dc2aa84bf104a34a468b82c10cde26b44c48e81003e39143a788fb13621cac272827d05ee014c7898b030dd20b4c0188ac90cfa03fc23485dd09d22ca46c88c55176500c616089891d022bfc6bb82a71d2e062c4f08e9f03923c0c26d810480532c0c014803106ae033406b80150026060458082d3004616bc4cd801906be084c57f82510b220a7c30f80550dc900c60c08b0105a616bc018834d07362c0c211846715d2006402a804480632c0c01889b313b100c60288029019a22844ba899b0302127c6d187a5185603642a280a7053e00c2028c1f7005203340c085af0046006414f805f008a03643808d910b2e33743f2805080ab017c4d9898080a30e5c0b6821a808b22844ba85450c9a337457f85bf163500c602f8a628053007c13e801f0e5600a406b803115fe27340c0891f10c201143dd80dc808b0cec4e6869f0fca0faa018c02901ae0cec55f81810b221fcc0228031160501162a482f70cf61de45f189cc8063008c01480d703021fcc018819508ce2c0416988f1030200a406b85450a4e0a7c01185ab0fe6164455f826d1172266c072403193362a42014c5af1606266c0188045107200a4018818113b2008c2c883ff08021c045bc830b11721fcc134404591720eaa014cb03005100c657f8b03005306041b24023960600a4018835506ae2d1c06a809f0a8a01541ac834d003e25d40118213166e063c06780d301aa00a4018835506ae2d1c02a809f0046084c59b80450a8a0d641a6801f04fa2b2433e8be303ba0bdc5b2809c808b25d41e9854506b20d3458082d301562b2c5df806d00e21784457830b10ae014423480fb1a460112069c3f70639033e13e86790ce605fc27b86fb0ada0bdc5db86df0d0101c61df807101931284455409d861602ac2f0831c804700a4580881312ea00346b08c93099e030404f8d17088614dc018835506ae2d1c06a854500aa3a5c1a68e8106b2203c00f827d0aaa1ba4169825104a609346948aff1aea20943168ac90cfa1acc4d380c9089212fc5f2868d1e063c4c72287e7015e02ac34c89a9013a36842b68023126a1bec4f0891303920df474f8bc5031502ae58082d3015626cc0388c6d1b121f4a055c8df031a31a45748c58813f00c404f8b0280ab00a4018835506ae2d1c00f827d01aa15144ba8055160600c404f890680ab2cf41098cdf03fa094457f89a90ada163c0e182050a9900c6014801f04fa03540698c49167a03d401880e90cda2e04128824d15fe19f4055871518021b4c02a84f0815700c407a80d3167a03a45c083fd1142033c0fb89750155015602a865f0a7503a601880f501a62cf445080cf03ee25d43688c590157237c074403181ea00a40698b0101aa2c0c6c083a3019e07dc1698975003e09f434e8697166e26a4055854517ca337c6a68257067615b457f81c30bde193c29588df0a6a1d8c01883c91856124c39140f5805225d400f827d01ea1a5c4d486b50d62353436c40f58052034c62480d512ea071c45080cf03ee25d446f80e9019e07dc46f8b0105a62c0c06981091396293c5248b9f18920f4c45080d512ea1c44339869501ea26cc274879e81eb07ec655818703b20c2452e82790e0214841d285930c9103a60eb8aa10e49034e58188a1019e07dc58082d312ea006407489070d32237c07a8a49149e034c4e089b3137e21cc27487250c360f82069cb03003203a445080cf03ee241c46f80f502121f5434c83d316020b4c4ba80f9030e272c06987f503b103e648381f716020b4c34681fb01a6042447e40f58d32241c067897511560ccc55081d681d3033c014801f04fa2c0416980d50c761df4099855115fe1d1c1288db2819f2c045038b02805300a458040c9847a2bfc4508589100d02ee6b3827a805300a405f8b0280d31a7434c8c5080530d541ab8b470051018651181a680b32c0c07a81170a4900a601483fb160500a601482dd160500a66788aff01aa303c1298c510cfa00a4128805918a2058c0b384010d3229e44534059801e178457f8ac90cfa0d341ac8c6d0d3203fc4fc883709ee2e2c17e893b00c21bea014c4fb160602ec580401f85c22c0400f8357005213ec38087210192391406782e1001a01a400f835700521c0463689691ac2324c26780c115a214dc69480591e263a5c1ac80e9101e3a042aa8b011a2e)) (q (ReplayFast.packedGroup 6 0x44d4805f175209444198b7f13ce1aac4cd8aa101d222b40b08a2d14560b542e8815100f6214c406416d957e2aa20afc0c701861c04105815f08d210f20afc15f04a207a42258109115a339c58a416195b22a042b1815082bf031c061870104161b82080cb03059622b41068ae504a22f944d6868d00322a840808aff049a266c2de8abf0f7e319c55f879d004613dc17e85870b86243c41c8d5482032a845618749135a284206ec2191792061438d40998a7a266c04c853d02c2057c4cd85930b220754128824d0b5e1cba04cc0dd0b5e18a42548625150e02643fd81d481bb05b406e85af133622941268b0112ea2afc4d68c2113ae2cf45ab8b03130200a40808107020613d428c8a5e82db16bc4cd81c10f6d037657280dc82cb014c02f415592261eaa0a7c22917a5053642e8840828b3a5c40783cc80d319f4099870d0142296c03441338e2a1c445c541319d02203c17740ab8c5e03c203acb0108a60b4c03a8177087501d605585bb160611840bb801f004a2c1c1b68875135a2afc2bd8991172201d2097c5bb02b2053a055cb0308c2089c0bb801f160e26b43c48b5d003e02ac583412d8452104420a82891ae20bd2095cf031e262fa2091caab160d042e5508c5481f706044d9843d08ce2c0a07cc9b304ed03d657f867d0ff616143bd40e994ba1952072c8b9160d02462338181012210dc1ff8c5a81b31a7434c821481af19f43b0879d05ce296c4fa86c114c500b66b0802c81a7266c29e85910c49033e7228daa819b004400a80cd160e1c0400b80151a4e2c02066cae5160223cc23489ad161232ac5ed80ab957e26b42d7899b148e06345c882511145027e5728227157e26b40bb8435013e2d74128899b1956319c051c9911a5d00de32e8653006e14ba04fc5cb0f8e085204ec2510fea2f2204dc22914a609ca038c18114522c6200ec8eb1a8e00746ac406d9a0e0cc4581406990761a2202acaff02aa196a026c7c30eed00e605681b90072026c0518260805b342423a818a8047017c3c48ae8803f00b400f80cb004601145c885ad18a22bb434e879c805b007c065802d008b09443fa8516805b008c00f802d1b5216b4065817700d208a40858991160624bc58083af008e114c2a883030f3e0c82016c045005a16bc0268023125e237c00f80690196266c02a891314f21f4c0848a49149e01b42a287dd0302148452e876080db2cbc34085df0b4634fc47b88f5160623844e58b8280ab22844ba899b182a1bec2f285e70bb62cbc299899d021214fc37385a71606272c4708b9280a317942f38b2e809b00b400f8007045219ac33282fd09ee20b44ba88a1139e1402022c0230c4e161c254402d803e001c3ed866b069a1e941148ceb0046368c4cd85af1322237c0168167106e180c5c18bdd11420a6a018c8df005b29e417e8673106100a659b8050803f007c06b85b1004a00b44528aa100622c04011802917223374022825110021fbc3f287e31066086c5a38287051221cc3e08b6e808b007c06c80d70e0216c4012802d114a2afc0188b0316020b4c0118b9119ba094440087ef0fca1f8c10d8185168e13ec54e82ad17061f0434740298052007c06c80d70e0200b455f803116062c04022804d02ce0632026c2d311be0bf43c48665102e37343b140298046189c2c384a8803f008c00f86270b0e12a200fc01f04fa00a4011804d02b21c4c028869d0d2e1694606404d803e1cac0168abf006209f45808b0305a6237c022818d0f1219cc6558665058a10ec471893d030e1c0419d8c7715020132028c8e70f3901160168b0316020fdc0a08125162900b60188b0316020b4c011802d1d02368c30683691312266c1ff840116f225d42d788a119ce0afc02285af03a5011617e8789195623cc02f8109167224f40c3812a805b00c44078c930046329c58f80291a5215f40068b031ac202a40cb85990a6e1ba458082d3008a00b40228031101e2c0400680291606204c6948d610046329c0548b1f1926065c2cc853705a6036406b881508d6014438080fd1a420f5c68b866f104a0fd43578d4711f60cdc02a87891b9a017a02ac0d700a23c0c58080d90e0216c4018880f16061ba4169802300aa06145a384fb1b2207c4396806d0a06272c23082ab153a2bfc17685910ff61bf430f406d9e26072474b8e9e80ab035c0288f031602203c58186e905a61a3478981c91d2e3a7a016c02d1b4618341b489751e063a5c2d788a119ce3a7c15f871f1446184c02a8d610152065c2cc85370aaa12fc789878911e639143f38d17015e0b04038405583a60632016c02d030a01b2016c0450062203c00f827d1926008c6538b1f005234a42be800d160602a40cb85990aaa358429b8b0105a601540af8a310f1228dc47988171446184c68b8f03097e1cac02f82c109ae38c40848b391b9a19bc47589cb030e1a7447d83371e2613ec380897506760bdc4cd85af0c3a228401689d50399015603680310052061c34e84fb019a25d404e84a103e2015204ec975003e00a4395803104fa12242b28c2b15960cec17b8679180e22840e38b1a80e32a6c0e4406d9c6201144078825001a35840118ca701522c7c64981970b3214dc2aa8881005234a42be8a230c261a1458082d316061a347898be51e06204c3748e971d3e02bc0e489e11a8e391452140559142) (ReplayFast.packedGroup 6 0x946538da11606391458f881308ce065c0c4853701fa3c0c690888502f6099c580417b87ae134c789817b1c61069e00f898d073200cc5bc880f1d2e3a0400781a719262c040068195051635846d080d5194e2c7c5818e45032e204c07e8537110a348405781ad08ce06247818bf90352099c60c83d7153506b606a8ca7101e3a5c0ce874f13c230642db81a9968e29141a4812a834f0a2c0cd41a19a2e06a20cecd290afa06720c8c1910865067e1ac88c2831b0d3c1a5819b069a06320cdcb4718a1001e003800c8333001c0064195801a358464984cf0181064643780091345026604c8b06831b0264583410b82162c1a0afc15f160d060e5618b0682ff0924583417384922c1a031c00900c505c6004819a82db00240cf416380121252074c0e9160d0586004890c82b311bc58341578aa62c1a0a5c30f160d052600484bc825f0024157411f8012318a08dc8bf160d041600488c4820329c458340f38a922c1a067c009091503165368b0681771d2c58340b9935a2c1a056cadf160d029e56c8b068147002422e409d9a12025204cc0090515025e5808b03102639147188aff0d26194c5328d091ac21f34695880f12d5025674b880f1a0101ee05c821c80730b840488b028013007c0048aff106a229401c89751336078c56a896280ef2bfc3fd899b0b22078c56a837104d100e60048a810eed009e580844b0189002604a8009135a266c55f88b9160200e40138c090e6a2c0c165807716ae01ec45c8ce680f7000c34e8181030e06145a384dd050e0ab44818b830c2a1dca001c73516ae0934581822316020b2c604849f0b5e04e44e48b5d147231b43ff810701e608ac655818d000614b427a80a70da22f0c29989770fee15e43358445035a323c0e2864480ef26b44cd8abf117216bc57287f5120e0f6c4bc8a750ea2047c506814b107214fc3544027812a26b400f899b157e22e42d78b01148e009c01281010ac204bc0ac877d0292047c3a8899b0b5e34fc2ec8ab2804f007c09c8d610012324c26780c1163e329c0cb85371b42348407e899b0b5e291c45c8095135a2afc15f8e9716023b044128f131876203c44b82e115b22a0458580351a2e0f5c33780cf160639147188813049208945328d29144a0d0c4f08d2b18321d4c2668e9f17e6009c264833903c626a40e54035933616bc5238035160100e600f8009117202544d68abf057e2c0478981f71876225c1708ae500722c7401a4039803e225c5408b0b15ca368461d82e1101e07dc7408e970272358464984cf01821ba45808ec1104a345c3c6853701fa34845818e450fce38c44098249015e290c6948d470c5a27843fc8c1914ca133468488991d3e2fcc696802714d213240da880b1e4e34ac52b87cd1e06078c3fd82a513521d8201ac55102ee32ac4cd85af031a028c12880970435002600483ff08021c6c24180bb08f222e455f899b006a05845a3833b10b60f6c2c985c31bad00d611488ef017604e40a785170102216c1278039172d00265808229001223bc022807b013a0cec03b8abf114a007c673803510521a640ba87110f3e23fc15284e90a12026203bc07705962c0a04ecb47015a053a03dcb01045200244778095157e0b4400088a5008a007c6738b0300ee171c01a869902ea04140b1871111fe0bda03bc8a519ce011411482150d3a1e7403d879f054a13a458a40099602025405e85cb018601dc45c8abf133600245a3809d160626b416582bf18da32ac0514077804a368400f81391ac202f465380a9018209cc3d985371a4203f46948b010b963b0441280951e263a040ab807700020b445e484351d2e1a7468b899b101e06a46be866f015e2c0c722874f13c230642668163020a0bdc1b88e311aee1f34532802d1a56046a0abc0bd045209cc0ab4009877a023424f800905a22354143883b070224644c5410593362afc4528ce705a2002460a81050b1a244c41d82ad14f207444198b7f0b3e27fc35d4163803e266c55f88a519ce03a433c89bb057e29e435d8a5b06120a94274809909e6197c3f78a81058a28b42e8411b9d3e202c098811a82c300946078101160104e6003800c81332a840f8879d0afd0256581809905c20fdc231813907ee05040b08b1501320b8423083f710961e7400f8897012a229456c8a7710021fbc50a8a5b06c1025638a809905c211841fb884b1602025435d416182ba058c452807a82bf20d456a896082af01dc06e4139824a2c02062cb01093a001c0968a1f027a34e2056c101181d026600f8c3a812b118416583f71306280c50c8a1b142e19fc339867d0cf22bfc25c809508c20b2c3de409596fe209c56a882d104e22944cd8095003e266c45284f711a2258c5408098812b243c2c3858d1352025203dc99b151101de581820b05961a3416580c701861c041058c6d135a0314080807b18b6172c003815f0896127409c8af1047e1a940db80ad00ee04a40ab415f84a20f8455081f11336028a062c101041601ec62d833f0596031c06187010b9622b41288ba90d3617744d68be50ffe03a455080c500be2a840f888ad04a2057a062c0c505ee19ac3558827108e2dfc33f8a2b145a150c29e8b1510a609044b984fd0c6220320afcce7133616341e8407b8596031c06187010416007c2e580010012057c4d489ad17ca1ffc0b68aa103e2)))) (q (q (q (ReplayFast.packedGroup 6 0x127c05a8b010b5e020c0f188a1011e2c0c02e810515960f8c0184005994e18642d180ab0342177c2f18043007a27542d38065020a2b2c3c2400381061fec4128d1711423a044cd8b01027235843c68003011a0ef41148169006e36840128699013634a43168a2301ae023c6ba819101be2c9438e800500cd035e68b88250f1a00dc6d0869902d22c041de8139011a329c0558b03058201241658d3302420ff4084811c80071e3404188251a2e3a042d78b01003e04e46b08b1f112e25d40f185bf15922c0c480837d0006228434c801915ba035a001cda107ae1fe43298ca70c5a269c6948d7503022a6407d8002813700645814037827235843fc862d1a52026c5e8803681073a0409c8d610106324c3c68189160600646d0819881072bfc09c808f194e020a055c2290b5e266c2c885a31606030c055406f827201bc57f86931aee03fc6b0809b1a52104c27580f480df03fc2d7806f01e201b40618b0281e3007c09c809b11420694653833d011e1a6444b897515ba050c06bc5bf15921fec2c8899b0706035c32440c992ea1a641fb84b902820322037cd75160603fc11485910b5e266c58081391ac2030c0368d1701b20e34060816117a21e0c29b89a71a4207e46d081e30ee20df464b8043023201bc0788051165e17a445085d482c304e465381a509be0062061c0bd0186077207fc5af160204e46b08c93032a2c0c165813302c21fec564867d04ce077c29b8d211b4205dc2a882a304ee03e40ed80ff1b4e183c1ff8d9b10722fbc3bb4161832a324c09c8d6115fe35dc02d86931a4207e401281e5134d04ce0ca8c930f1a04e46b085371a42368468b8825006618b46948018819f266c58081391ac204cc0678f030dd20582099cc930dd2058478183ed08962c0c16581630fee136c5a6843f031211a433e86bb114204ca0b1c97b1605033e06780bd1606030c0ee40cf9602033c4a78b02819f08a42d7806d01b204e402283ed093a033c56588a1133635840a48ca703b2020c0d0859107c636842d18a790faa177c5974149960205241f6849d019e2b2c450899b16020f8c1c381e316060b2c52c84f714f20fa43de414995fe0cf40a441299d2e02ba047c73502c5020e68b83791ac22bfc6bb86930136269c047406d803e22840bb877d02721c4c5808453008e01144cd8975112e21543e187c504ee23cc58289b308d2064c09481cd1956191c0ec8ab716060bf427b806d0106109c0aa86fb060612842bc83b9031e2d120f4cb031c8a07220b0c01f1d822c0c72281c911f62fe444c816083cb2b445a5878c804b00946d041e38c52034a0b0c01f1d8205845348c6f18323a5c4f041df96022b44133878c83bb329c0638701004a205458082cb04ee2c0416581391ac202440d041bb82de112c15287f70ec1047e09c822919d604140dd8bc901ba06141ff811e83b3266c52341b38366007c7608f0317f205bc0df8c1883af25dc14841d5849a228a0e9c3f702dd058e13d801102c5074667481a78ea6069a0e7cd2d113a25fc0b041cd82ee20ac2a88646839705dc62d41c9960238c440141c78f061ecc1c68ca717b6345a07ac1390d2635840fc89a70f061ecc1c68ca716e6345a01bcca71aea269c01b403181ea00c2037c71900dd071644d8ad3153e05820d8cd61144a11d437f414988960fb424e8149019e08cc45e8acb10aa10fc46b86a708d206c20e1c1670cca00c20d8c79f02e905c65258f030dd22b4c431817080cf1e74033405595fe2b243a380550362078c13141b18d321fd411983d8805b2c0422584ee803b19745328a431d2e007401689e1012a30640d841c1822a24820dfc80f1ac506e647588fa836f28943f641b589a2012c37141b3901e23ea093cd2b0261046608c81270efd0276740809c81e302341de80f08363226c00441ad9d2e27820d4cf03183211cc0b7cf131e061ba40b7416d8dd205b20d3ce9f1439067e5128998833b01d4760419995fe35dc4de41919ab2209440c418f9602011c0f281df191e2eac22c8302831708cc3b041899a2e0e343c188251a5218b45118b4881930324067416f913217d40b0416b82de05aa004cab5001225720bdc007031105a611480070bfd05860c88161113d03de00487a0812f066404b405981ee01620aec0071a31034e3fd80d2825b001c096414b8012198a0a1c15d031d013e114804e80ab050c02a4137844a2c0a07ec00902d1039e4c28b0681b700244f740b5800e2e5a059c22d160502860c58b0280c3001c3ed40339ac2018200ac53701fa2222007c01506960d5405980b50002003c0cf8c2502160a2c6108c4901e61bd4581867d07a61a6c2938975064629e45978a95014100561a5835501ce005c0008015033e042c3fd8c2101761d94079814b026d003e00783550696039c00b800101b600cc0cf80d50216052c61080f30ff604de58187970a7e26a45468622801f036c4c683990066069c1a681831d2e032c6498b01001a065405c8d6102f62c0c56887fb0cfa205429b80fd1a422de400780d5194e2e4472287e7163e06746d581a915c2089c4518551026e06246038bc1071603d20d4ce4501aa329c412800f102620546948d1707ea08b443d8999183216dc0d440f58f3203d20c4c227166505ee5bc80cb0066069c1a6898d0732003c0068d61032a1ba45808c9301aa) (ReplayFast.packedGroup 6 0x2f1400f819500b600240fc8e451d02194c3a780a116da36ac6b08a83097e1f9c5808b031026203c40f8d2b10ba05342668020804b000c58082cb001a02e4282831b0256015c4118409080a01f2010c0031a52345c5808b03102639141458da1101e3a04412800d00162bfc3498d77163e35846498e31098e130409f401f800600340ca805b00122bfc34981f91c8a3a041458da10ca61d3c0508b6d1b56358454184bf0fce2c045818813101e207c412819d02d60e244cf8c191a523c4c2db85391a56025c69687b109923a5c405401980162bfc6bb8b1f001a35846498b5902d6267c210400b9602002c1658b028017000c4cd80e50202006401088371072007c00580248033000c05c85050cfa2c0c00c8c69133616bc013883b003e07041b840278006266c07281008043000c46d899b01ca086408080030172141433e8b03003231a44cd85af1076007c0108370804b1f941138a790d361a02010c103020e20fa00fc003107203cc610400b933616bc3cd853f0015006600185af03c6266c46f879b0a7e1644282811b0017000c0ac4009800600346b080b91602324c0048ca7003216bc4cd8909104a007c68b8443134e288c6bb8d750c5a0934694867d03c606044e98103020e2c0c59882cb08ce002c41d814711be055c381879a803f000c00c890900122f6c653401980061682005c0030172141458082cb18d2051c18d4009801a35846498b1f06ee065c68b89a7104a35d41138a230afa01c4694400586561562001ce451606000c0028b01059600640484003800a000c7188a65003e203c74b81391ac2002c65380a9018215545808ec119261ba458f8b03032e204c1338181169a1ebc29b81331e063c4c44086850d0603da002c1391ac2002c65380a90182155471887b30a6e2204694880f1d2e000c00482510ff61fd457f8d771b42269c69084350d0a1a0c68b8217026e35f401080451606031c08f80048043203c74b801f027235840058ca7015203042aa8e310f6614dc44080090fea3684690868500061a0c09b8ec114ca1fec57f8d771a52094421a8d171afa06c43498217178a06b460c84cd134e20945808c9318762c0c0108b1f05c2204c00281a703e6018c0b84009803e04e46b0800b194e02a406085551c621ecc29b8881000629942d788a1101e3a5c4cd8b011d8200943428683001204dc740849f1606204c165819f1832133401b81d91722028c482835106a6314c0b38063168e06ec20c8164804b002c69481391ac2329c05480c10f6614dc41280330a7206942d78d21004a01b2004c1391ac2002c65380a90182155471887b30a6e220440780030d0a06e40048b028017002c0c08026806f0fb40e9402780162c0458182cb08ce05f421b83ff14c2006200ece971331002e5808b030596009c00583f708c225b426980da801738c4001801f003a2c0c44b800b167a0754026400b82661a0c58082cb004e018c78181391ac234a4005841319262b4429b8881102639144428a65101e1ba47608f131d2e03da013c01f02723584694800b1c62104c00e8c9315a214dc4408b011606204c7228885112e203c740803707ee009c69081331b4227540ea874705d500de00e8e8102723584694800b1c62104c6498ad10a6e22045808b0310263914442880f0596000c13b813303720022013c0031c6206e401340099602204c4078027003e3b040018e3114ca34244758b6d1832133404a8008804f007c76080031c623c4c74b816c803b007c09c8d611a52104c0018e3116023b0401d8cf3004e368419e8229017a2bfc0e38517008a036429b824704ae04540898d210d0a203c01b83ff05a22c0c0a588131d0223ac094801d16020b44230812f05560c9a00ec5bf1c8a29946848b6d1832133400e818a806f007c0138139093202f428b810f101e38c4580803b1b4235846948413038e14dc69086850226045411480d9008a0cf457f899b00063b043b58e971d0202bc47581bf0b5e30ec5818149183213340b784610406321a013c02700a60fdc45087f516021a6458181410f3a219c02f84f70466192448881750c22284c2a14027960600dc7188b010076000c165805d007a023c6788e81030a009c01c88eb0d0a06ca01ecaff0b7e015201cc1391ac234a42098d17071a1e0c29b80f501e235da01bc0bd0b8e01b2004cb0110ce3c0c44d86e9001100c65808b0305960c14154816e803b2c04152816e800b007c7608e97101e000c7188e8111d6278460c84cd1602204c09c816d1e2604943748f030039000e7188b01027235842d7806f101e000c0028685019e3c4c1fb803116060b2c23082a3114205044af843f0d1a03f40b2803715fe06640648da0806f266c56481e3171500c6001880f00de38c40028685019e3c4c581803105462c02018cd170f1a0e341bc8c930f06329c4d28018800b38c458081391ac200ec649819515062c0c44081df0a6d000e00181391d02127c2d7899b1602089c118817716060b2c15188a304a2154407c8cab000a16bc061806c800b25d40ed821104ee119409d80ef0a6a00fc62681050e02137456580eb010a078c55b851f15fd000e00f8003192630ec002809b00710016740800319260184335801f0272023424f80b516020ef42d7808303c6225c3fd8591133635840028e810006324c030866b011a)) (q (ReplayFast.packedGroup 6 0x1c114844b004e04f425584a5082202c40718805000a0862013c0091602112c043857903ae134464c88e4804b0024114800701c201e421f40238012003c1148007005a31e2007c00f15fe1ddc011802700b5003e5808009000602f4114800f04322c0c23082cb004e2bfc0228aa50381003e004802f00122bfc581800301061fec4ba800f017a009c02284af089604942028309004200c401580250066363c2b98944805f2bfc0178b030006020c3fd89750596003c2508363017a009c11480450cfa0084015803f006607c400c869d04321e7408a811305fa297c18d823d02a60cc45ce8366801f00244078e971606000c6d08d75000e35840178c4310ee209457f80831a52104c2758d21097e1f9c021808d01023a0402a8b011c6207a405782df00ba01dc40981bf05ea345c1c68617134e194c51d8e9f1b5e133402480091606017457f803508c230c409282ab1e062cac02f82ed1d82003c13f404980da3b0400780be80870024017800704522d3a01ac46100e60fe421f402f80122c040178003017a08a410c825716060b2c2258007006a0f14021800900e22c040178003017a01bc0964043836a201201ac00900e22c040178003000e2c0c05e806f0452086412b82cb0896018c148804f01da012c0968804805f002458080bd004e001c6b0822915fe01146ba8b031c8a0b2c01a83af00fa0f4c05f8d29001e000c2d780750826066c5ba8da10026068c06c818d010200bc0e38e81134e1e4c69081c900860aa402c873100f60d74024897500ae29e459780510bc61bec48c80b70ce2034c27b40438012391458181af1d2e203c05780031b422bfc7818027008a3c4c01586e900a6006c00c894d147601a43ca8652806b00247228b03035e2c044098f031c622bfc0228ec1000601dc0418035001238c472280031b42001c6b0807116022c0c03b8d17071a030404187830f2634845218d75134e3b040d788131e0602f4114832f06561344194815b0ca629940db8a2517f2010c00482f105e6013a021c2190086102c618801d012630640e2809d077a0dcc0048257048e3c0c7228b03035e204c71880071ac2345c1c680c10f061e4c6908a431aea269c3298a65036e2fe451281170452102c6188093003a30640e2809d011608242364043944a06dc0df81a8806b008401a802715fe01145808b0305961184595883b136900d67898c670dd2000c6d080071ac2345c1c680c10f061e4c6908a431aea269c57f804314ca01ac1b78652806700241148aff006600d2041c009017a06041298212804b002457f867d004e08a4022802501b223a411e8d0480fb000c6244079801208a4003840f081a06aa03bc00302ee36da038c00916060174580406f801208a40c2821480db3c4c0f381ce802700240098017033501ae0018da115fe194c2d781e3192d01965af800880c70024255872880170024005833c80c328943f640038006026202fc0031575016e0018077160d015e001810a80ab000c035405380060512026c00302bd011600181828087000c0f5403f800603a201ec00314cd00ee00180e68073000c2d040378006308201ac00310f900ce00181228063000c545402b80061baa014c00301e5009e00180e4804b000c0624023800602ea010c0030171007e0018c248037000c05640198006029a006c00317962c1a005c003121100260018e45001a0654005805b00122bfc34981f9051636843298dab16022c0c4098d61150612fc3f38d771926006c0b986b3178a343c05987ed00323b04695830d16da3064266801f024a3c0c04a8870803f000c722800d00162bfc349800905163684329819500b607e46d58d611aee324c00d8b0302e61acc5e280b3150612fc3f38d0f0fda2c0440980191a560c345b68ec118321334789809514cd00660018e45001a002c57f869300120a2c6d08653032a016c0fc8dab1ac235dc649801b160605cc3598bc501662a0c25f87e71a1e1fb4374801f1e26008400180b90032002c57f801f16020e9c2d7897512022c0c165800d08960a5425782c9023a2324015864509ea17b420480d080433c0c7188d2b0ea6051200fc0031c8a00340058aff0d2600241458da10ca6065402d81f91b5635846bb8c930032006c5818d1702e61acc5e280b3150612fc3f38d0f0fda34a45808813101e209458f82db024a01e47818e97003a329c2398d2b061a043474f88711c6211c200dc00316022c0c16585a10aa22c2404f8b068033000c0058aff01721414580828b18162c0c08582cb00322c2458e80348033000c0058aff160600640bf8d291d820a2c6d0800d0d2635dc6b08c931a2e1acc3168bc500063914006819500b6002457f869303f20a2c6d086531b56358454184bf0fce2c045818813101e3a043a7881f01422db460c84cd104a34ac04b82c3176a21c200cc00300162bfc1458b0116060b2c605810b017200640c08201072e2dc40118cdd03ee0bf200cc00300160a2c6d0800d15fe1a4c00c8bc5003e065402d800903f2391474086530e9e02845b68dab1ac22a0c25f87e716022c0c409880f103e0b2c605810b184a02e40108ca701aa0f4c66f824d12ea1a740c3866d0052050c3928c710fa629e41b18789038619cc6e68d2b165e053429a84cd0062009400d85fa8043000c005828b1b42003457f86930032) (ReplayFast.packedGroup 4 0x345c6be82cb104a0a1c05880271d82005c0078009000a3c0c72280031b42001c6b0822900722c6469484130016329c22a85371a4200ac0d08dab16062c0440980151c62299403082cb050e02c40138ec117f2289468b8d7d001a209423083f91b9a212c74b801d183207140e887cd007600c200bc1a916da00dc1868d2b0f9a013429f8028802300240078039000a00441fc8b0316020b2c230884b0056373472280031b42001c6b08229163234a4209800b194e115429b8d21034236ac40980151c6229940308f03144a3a0451d8b6d08e6007c01089291d2e203c0188e9f1a5636bc09881c4802300240078b031602204c72280031b42001c6b0822900722c6469484130016329c22a85371a4200ac0d08dab1c6229945128e8114763c0c00a80611e261ba402940058012003c00b8011160600e458082cb001a08a4003844b025a008c0168805000a0cbc63c40318012003c00180070072002c6538229163234a40158d171afa35844128da1006100ae0048b0300722c041658003019a072c02a802a80632ecc3e6402f8012000c38d814e805700240078b01077a000c2b484350502114c02383bb049e07840bd40278012003c1148007094e032c62881110432061c2ac83cb00261382011c009011a019401140058012003c00f8b010006))) (q (q (ReplayFast.packedGroup 3 0x39146d08d61163234a42098ca708aa14dc690802b034236ac7188a65144a00540308d171afa0b2c00c801b001a20947408055003e203c51d802f0e362db404080d9000a3b042d7894302aa3a5c74f8daf099a00dc673876102a2019c2348ba50e4e00943b68f030f9a049c0e240058012003c5818b01102639140018da1000e35841148039163234a4209800b194e115429b8d21005606846d58e3114ca28947408a3b16da00540308c19099a02740e28bb500790006008800f001200140008b031602204c72280031b42001c6b0822900722c6469484130016329c22a85371a4200ac0d08dab1c622994512801500c2) (ReplayFast.packedGroup 2 0x30640d481c508c207443e68045037a26d40bc883b15f20e145484011801e00245808005077a000c58182cb004608a400384a7011a000406e824f0486004c0138111033601fc1a78135088a0cb422d80b1112a057408e804101120292002c009001e000c00380390016266c114800101ba09445818b011026)) (q (ReplayFast.packedGroup 1 0x34a4209800b194e115429b8d21005606846d58813002a38c4532806100223b045fc84a71336000406e824f048609445128d171afa00344128e97003a) (ReplayFast.packedGroup 0 0x3c0048003160600e458082cb000a008c7818e451b42001c6b082291632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008a050000000a000a000000004000800004000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008a050000000a000a000000004000800004000000824000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008a050000000a000a000000004000800004000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 107, 122, 157, 159, 173, 175, 204, 206, 213, 215, 219, 229, 231, 234] 0x4a008a050000000a000a000000004000800004000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
