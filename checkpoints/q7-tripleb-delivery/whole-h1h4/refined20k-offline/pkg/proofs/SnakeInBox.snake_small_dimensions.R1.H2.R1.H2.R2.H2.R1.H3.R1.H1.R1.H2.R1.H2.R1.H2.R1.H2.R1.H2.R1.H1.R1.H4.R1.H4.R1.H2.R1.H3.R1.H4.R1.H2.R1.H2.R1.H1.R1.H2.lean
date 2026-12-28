import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5568)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744a81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x15687c)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a855)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c2344668c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a473869)) (.fork (leaf 0x1d22a452889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62744d893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd219431825) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19a2744888d) (leaf 0x122814))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x63e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432835) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1422644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1528f4)) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13625c49883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744d895) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(finish h)⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1962ac45883) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x1b232463889)) (.fork (leaf 0xf21d439835) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722dc4b837) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844f899) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x16228448889) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3346284d)) (.fork (leaf 0x102a03) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23646a899)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2402803004003004)) (.fork (leaf 0x1101b9) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e25c4781f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x19e2444788b) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56831) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xf21dc39867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1b22e44c889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744a893) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x10d1b3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b8e6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x19623445883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa3144a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1a224447889) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x1021e43b859) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4d893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7506a)) (.fork (leaf 0x1722d454839) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d8ea)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde1b43582b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744680d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1942a835) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1722644a889) (leaf 0x129822))) (.fork (.fork (leaf 0xd619431823) (leaf 0x2023fc70881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1538f6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ca38c52865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12681c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de344678cb)) (.fork (leaf 0x14622c41803) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x14c868)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17e2844f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x15a2744688b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e2bc4782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2b9)) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc32835) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c71867)) (.fork (leaf 0x1171a5) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x110a1f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x176ee65ca)) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239471865)) (.fork (leaf 0x1822844e899) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x12e25449883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10f1f5)) (.fork (leaf 0x1e62d459893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c457891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1dc39837) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1558fa)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239452865)) (.fork (leaf 0x1c62ac51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc52895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0x13224444809) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb656a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x11e23445883) (leaf 0x120810))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1887092ac)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x115195) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ea2d452835) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c234466891)) (.fork (leaf 0x14224447889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x106a0b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22c454889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b839) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1e638c59873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d432835) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644b889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0x16626c49883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x20220438841) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x17a2744d895) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x15a2444688b) (leaf 0x121892))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1a232462889)) (.fork (leaf 0xfa1d439835) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c71867)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1518f2)) (leaf 0x1a631c61883)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021f43683d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235464859)) (.fork (leaf 0x1b627c4d81b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da334658c5)) (.fork (leaf 0xf21dc33837) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1d239c72869)) (.fork (leaf 0x15229c52889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023c460881)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x181efc2a8)) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc29833) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1111b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3446788f)) (.fork (leaf 0x110a1f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433865) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x19623c45883) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x172ede2a0)) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1c22844f89d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1021e43a869) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x2102202402803004)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x13e2444788b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1722844c889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023f470881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e6f52a6)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10616f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x16a2644a893) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762cc5583b) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x164ec2298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21c434865) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19a2b44688b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bd)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e29c4b837) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1776e75cc)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744c821) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469853)) (.fork (leaf 0x16625449883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2ac4582b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10d19b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x118a2f)) (.fork (leaf 0xe21b43584d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234467851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ee1dc39867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2744d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b472865)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722d452835) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e32c6388f)) (.fork (leaf 0x19224444809) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15eeb6294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1922a444809) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc588af) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1568fc)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0x10e195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2944a835) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x12223c46889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1722c454889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b859)) (.fork (leaf 0x1762744d88b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xea19431845) (leaf 0x5b036)) (.fork (leaf 0x1722dc4c839) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21e434865) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2844f81f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c69897)) (.fork (leaf 0x1722644b889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a6ed2a4)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x14227448821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x16625c49883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2b45588d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32829) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121812))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2bc5588f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1d439865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2dc59897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x151872)) (leaf 0x19631c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1c22844f899) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b6354698c3)) (.fork (leaf 0x1a228448889) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1021f43a86d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x17627c4d81b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xda19422825) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2f45d89b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c4578a9) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21dc39837) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a7) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc5a899) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1aa2744a893) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xea1541a815)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x160eba296)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be33c6388f)) (.fork (leaf 0x13623c45883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2644b893) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722dc59897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1822844f89d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2d459893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021e43b839) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4d893) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x79072)) (.fork (leaf 0x1722d44c839) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c929a)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d432855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22644a889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17def42a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10e1a1) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c6585b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c8e8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433829) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14227c4b81f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bb)) (leaf 0x1b234464889)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1776e72a2)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e899) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469893)) (.fork (leaf 0x13625449883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1161f5)) (.fork (leaf 0x1762dc598a3) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c828))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b435865) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x19e27c4788b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c457891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3346588d)) (.fork (leaf 0xee1cc33837) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x1d22a453889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b627c4e89b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x85)) (.fork (leaf 0x1822e45b899) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x184f022aa)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x15224444809) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622bc5388f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b866)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de33c6584f)) (.fork (leaf 0x13623445883) (leaf 0x120890))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x188f0a2ac)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x15a29451825) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea35462855)) (.fork (leaf 0x13e2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0x1da1b435865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e234466891)) (.fork (leaf 0x16224447889) (leaf 0x124898))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a23346284d)) (.fork (leaf 0x1021e43b869) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x73066)) (.fork (leaf 0x1822e45a8a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744680d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1422644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x153876)) (leaf 0x19a31461845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x12622c41803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x19222424809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21c434867) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x19a2444688b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc32855) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x10f1a5) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc53837) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x176ee62a2)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181e3)) (.fork (leaf 0x1c22844f891) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x340580a012223846010) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16a2cc51833) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec5983b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238460881)) (.fork (leaf 0x1722dc5a839) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x15587a)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239462865)) (.fork (leaf 0x1c629c51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722d459835) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446784f)) (.fork (leaf 0x112a23) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc558a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a433865) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x19626c45883) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x1a232463889)) (.fork (leaf 0xf21d439855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1736df2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4e821) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x1a224446889) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23344684d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x610a212422843084)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x168eca592)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be35c6785f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x15e2444788b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d42a835) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e470881)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c43786d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3a472865)) (.fork (leaf 0x16629451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa2644a893) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2582)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4781f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15a2744888d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2bf)) (leaf 0x1d236464889)) (.fork (leaf 0xf21d432855) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c63897)) (.fork (leaf 0x13225c4a889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x152874)) (leaf 0x19a324628c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1822844e891) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a625449883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3785f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11219b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21b43582d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b806))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1762744d893) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x87)) (.fork (leaf 0x1722dc54839) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x185703604)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da39462865)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1aa2744a815) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c678cb)) (.fork (leaf 0x15226444809) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc5382f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d41ad85b9142a18221f7c8a310c623721f6c9ff0b8e18221eac39d08650f4611a83b910fa248a1e7c3db07c6017c2088232879b117422f871a878f148c39686f2837f269c0df89ac878b2f0c5b787a0878709840cd825084ab063c12a43c197162d0456d8b9e87772f2c5988c9d16590ee6497892904690ebe291892f11c10eb61d884bb09010e6625f8b7b17850e564db8394872f0c6418d8212872b26ec11a43858e3e2f1c1d8845f086d0df625d84bd0f4d0dee07e80ff04650dd64a5894f044108465e18211182608321a8c393136e26c21a0c2cb067f0c3c185821286731a945e184bb178d0bee18a831304250be617c82fb04650cce84890a0856b0ad476b4331856a3b52196c2b51da50cae15a8ed0864f0ad4767427f84fe379a184c27f1bc90c1e13f8de2860b09fc6f0430384fe377a14dc29b1bb10c0614d8dd485ff0a6c6e942f78536374217ac29b1b9d0a861508db485e30a846d942ef854236c2176c2a11b5d0bae1508dac85d3002c6d242e3855a353a16fc2ad1a990b761568d4a85b30ab46a442d7853e350216ac0cf1a550b4e0678d28854b0a9468c42d1854a345a154c2a91a150afe1548d08853333ec15f829919d90b3e15f8ce8859b2eec2c042cb86d20d62163c72518ba1c8a162c7290d161bc2161c6550cae2f5a07ac0f517810ad676580011d9905ee0bd86f285571bc462986ee854734846918074854336a411e8daa8537372c6e6813d8d5a2f0c09e8bc6852f09fc7038e091bee37cc6f28dd71b820a366db8c0d1b710a066f486d11bd509fe6ed82651bb903766ca8d93180e35a2068cd7d01ba35fa005c00b1b1e35f46bf80e500160a7c1568d8f01a234fc6a78d6100160ab40678d8f01a236446ba8d771ad235746a682c31a7503966a98c051aa903466bf8d7d1a622fdc699400b858a03441568d51053e350c1558d2f054a347c0728281051a0a5c14d827f0016427c84e8cae8017002c65e427f84fe332a14dc2a119a90a5e14d8ce2851b0a5c67942818502340a072c2a31a210346156829f019e0a941548d651ace354c6aa8d4f1a7e35046988d331a56346468580e505320a346758ced19ce336c0688cd881cb33ec67a8cf701ca0ad2162c2ad053e033c6bc8d7b1ad20b046b08d4f1a820b0e6948d2117e2348a160cd691aa62ffc6aa42bf857e335c11b8cd8857f0a3466d42b58c4a2f02156cd45047e351a14fc0cf055634b2067c2ad056a0a7c14c828d19fa33fc67b8ceb19da339c66d80cf19b10ad61548d0c855b0a9468d42ab85560aa41518d0e85570a9468e42a99a0a000c68342a59a2608ec68a42a385020a7c6804281852e0a04678429785360a5c670429b85420a6c66942a185420a8c84e909b19590a8e0058cba854309fc664429f85020a646774281852e0a0466f429785360a5c668429b85360a7c84d909919550a7e0058cb8853709fc663429985020a3466e4281852e0a046674297852e0a6484c909719510a660058cb6852f09fc662428d850233341468297212a424c6524297801632ca146c27f19810a06140828d212e4254653428d801632d2140ccc304ff2ef465f400b977232c2004c00918a2002a13ec009189e002a13cc009189a002a13ac0091896002a136c009187e002a003c009185e002a002c00517ce001a132c00517ca001a11fc00517c6001a001c00517c2001a000c00117be000a11ec00117ba000a11dc00117b6000a11bc00117b2000a11acbbf17762f4a119cbbd17722f42110cbbb177e2f3a109cbb9177a2f32104c00b17560022101cba3001507e65c2800a83eb2df400541f39482002a0f6ca3f0015074e51e800a838b226c00341c3912e001a0e0c895000d06fe44880068377223c00341ab911a001a0d4c8590005067e42880028313213c00141879096000a0c2c8470015060e422800a83031b1c00341778d8a001a0bac6c3000d05be360800682d31afc00341658d7a001a0afc6b9000d055635b800682a31ad4003414f8cee000a0a6c6730005052e3388002829319bc00141478cda000a0a2c5b1000d050e2d78006828316b4003413f8b56001a09bc5a9000d04d62d38006825f169400341278b42001a08fc59f000d04762b380028233159400141178ac6000a08ac55f000504362ae80028217156400141078aaa001a06bc551000d03562a4800681a7151400340d18a0e000a067c5050005033600385030009032e00385010009032600384ff0009031e00384fd0009031600384fb000902c600384f90009027600184f10001026600184ef0001025e00184ed0001025600184e90001024e270800881231354004408f899a0022046c3970011022e1ca800881130b5c002408785aa0012042c2d30009020e168800480f30a640044077852e0022039c151000901be0a7800480c30534002405f8296001202ec1490009016e0a3800480b3051400240578286001202ac0990009014e04a800480a3024c002404b80c20002024c05f0009011e02e8004808b016c002404180b20012015c057000900a602a8004804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x124a07ac02f00ea03d45e0859b036a132c01a8027004a0c9423a81d3102a09340c78bc3106e0c8c5e08a270a7e126a265c02f006a0094011802700560fc224dc49b178111e65e1846f16de11e20a8c15102aa1ba2264c6a508dd131e5e0853f092913163b58769044111be4b4846e897f1cbc3948463037e08d20dac0f5178228dc2cd8027004a14fc24a81b51076126a25cc92d15a2237a259cbc312c20f145b781bf0f4e057c11a449b8c7231a431d4495978220ac2dc863883eb2f0c23687a103ea2da45eb4493891a0f143d3815f0923051411a448d8eca1d8c1104419a0da418c20c447fa06a2b7481b44798f42269c3b287631106088223ac8030b72182207ac0f5179111c62e0860887fb05240a387aa836f105422740f5836e02040178075006600ac01a8003004e008c012823701ea06dc0408471178611d407386a508f103d65e5842b087a03d4012802f087a01d40188035004e08dc073840b036903d607a8bf517860ff41f688a508d6237430486070b821a9434f822108ce06240c3847b943e26ba205ca2f100618241c6840a88c3069c125440b8816051c36685bf08c21bb221ec9ff087911e65e18075004a08dc0068b6f0646105c50f896106520882191c35706460d6a23bc1470dd511d60178075005600d40138023004a0fc401381b7010201d401283f3036911c60178075005600d40138023004a2fd41f88027036e2fd4012808100ea0fcc0da43f1864a03d607a880307e111be4b3822087e728bc0188035004e0e341f983d5178d0fce11b800d10061b341f9840b0dda051c230c6fd0df61184110442391be108c0fd446d97861eac64187a288d720540cd824c88572b741d2842e884f05040b4823487eb1c6c63c871c87d724ac4968bd68643228c43188dd15ba21741d5842e81eb093c07a8317902a074e3048c690c0d06de1908bc3036e02040178075006a009c0128bf3062e0c840db8bc316de00bc03a8081005600d40018027004a08dc0da80e901ce20d41e287a30eca1d8c0ce8221049a259c40a83250c12181c0a081830652074c334866b09e6177450f85da862f2f2c0cd81b5049a039c41a828b102a0c941fe86090c0e170450f8bcb1786000c11b8bc70762121c2418b7b062e1e8c0df8329028208d411087290d960b1a194c883134d0c9650a89ff06b506d612581b5049d0c865fa81b7004e00940c7824a84ab205412a4297828608d210fc1fb0d061a2c11082351152217c46e41fb8dd631e437441b7836e2f0c411808117e6071c5e5830d1786208c0e38bcb074a07360e38bcb178612242418b7b0ec21e820e3c3f5178506de0178035006201d44018ea10082387c0138de90056364c17482a1004a354c0118cf505320aa415282d505ae0b8c6b08d691aea0a8c6938d3d05be35746b88d8d1b420bc46e4829b04fe37d467382cf19f20afc1688d251a720b746ac8d6d1b1236741778dc7052e37dc18083091be6380c70e8e31010234cc69a82d91aae35ac6c28d9905da370c17f83071be237fc70c8e2d1c9206dc6db8dbd05ee0c146f78dfb1c2a38a47228e5d17ea3abc1f880eb07220e341c983891afe3c946c08d9705d636ec17a83031bda37e47088e251c82396473981c7004601040138427178d071e7058e0d1c4638f472a8e6f1d122f1c0e38e691cd6398472881fb1c6a38e20e3ce851d3a3ab475d802707aa00d401886cd10061bb43958ebf1d920ad423580310d9a00bc40180350dda1cbc825872b1d7e1ca437590371f963abc7bd803300ea00ac0208003004e08dc00683f32012071c017803500ea0fb47d288031d4200945068a1514263d9c7dc835921060ca4186896b06420c948298f8f1db23b9c76c8f5120be40a483b8fd7211200cc78880451e72006c77b8f05004e0e740e68237002229a454386850442228c441885c839b3f94216842f07ba3fd422f84530882103c20a83e907ce41048378bd520363ba4833821f1dea39fc7818e991e1e3aac7908eb91e6a3b1c7a583311ec23b947bb8ef31f163c047d08f0d1f6a3c747e38f311faa3d1c7f18f5d1fe63dcc8018f87202a3e748128fb120623f1481e8fd3208e3f848288ff120b63ffc832901120da408421541c78c0e107c1ce842d085e117c2298441039a228c649822111b61da415e81c710462dbc38d87ad11fa050414e89a8838f0fac0e3446b97960ec425d841c88cf050c1dc82350386236a231cb5f16ce2f5a230c8a308af220c48d444f87be30d41f043d595ba0f54623842e883b2f2c0ca841c887b28541868358853b070c11a41cd883e1b3446e88df0772050c21988f10e36208c1f582bd038f0f7425081cd038e0a745ea43eb881e0fac1f38bd5042a0a740da820e886726bc64d89a8885741d4816907d2076421c822908f209e0ccc82b908d20c64214835907320f5087e73a821f1ced109e09d845d0315109648e8c9312350fb640183ec884705a41dc43d595ba0f52210cc71083f1a1411088a310ca237220ec499090d106683a906b20fa41cc843907b211e42148468332882f25bc3b285c10ad1102e37586f70dd10ff61ab830c836f06dc0e48027004a09340188803025a00d436686eb15ba2f240138bc7073a10ba1fdc96d04410fe63af8bca87ef09e42674081810216745e143f58ebe0f121f9c9690b7e1dac2b443f187da) (ReplayFast.packedGroup 6 0x284c308864b0c8e0c445e381f502ca1bb411a872f10fa118c4d889c517ae00245c984ce87db00ac012802301022f0414280fa87ab1a1c1ee41f587aa2f220f8c1270469051e3268a4281eb03ec5e040eb900611aa040c0810062009c012802f006a03d40758033000608dc0a3802501d6009c0198031005e00d404083ed17920f545e34147828e2f241ea8bc6828f2f0c2878325099606c4276883501d22294240832501d2229446f892b09722f0c0d884ed106a143c0a3880d102a204c126819d03ea1a7c1dc8137084e1e9a0a3c50f178606c42768835064a132c0fd81f101d2229446f842308da051c34f813f077215ac110896d030e11ea240cbcb08d6108c0cd849d178e1204352869f027e141c2b582210312061c23d448197962f0c3d184bd073e121a213cb6116d20faa18bc4cb0af215cc1f7886b062e08d411087290d961bba211c13708450c5e2658579062d0fc65968c8516650fb60d8850f09da2fd45e0853f145a0a2424d43178ae60fbc43582210cfe08d20f8c3250aee13bc07441b1864a200c3668165090203a61ad8c3b06ad0206013808117920f545e34081804a008c013802f006a00ac07583f1064a0fb40f88bc3106a1444013802b004a008c0178035046e000c07583ed064a0fc40f88bc3106a0204074846b17960c5a074c0250046009c0178035005600cc01880eb07e203a4040832507da07c400182370a1606c40128023004e00bc01a802b006600c407583f103f60c94303808109960fb40f88bc3106a000c11b800d0a12229420b88df1252109c23686a50d3e08842338189030e11ea0d8c50103622f22288cbc10b3614fc516849a885710ac5e4450f8102166c5e044ff9ec23dda191d05f095a418218bc4ff064506c630485c1178620d430384cb03621a9434f822108ce06240c3847a836307ec1d284970c0e229446f8929084e2f0c3d587a303622dec24341f197ea07c45e08317049914367eb826d1fb1142e5e580250046009c0178035005600cc01880eb07e22f045fa8237000602045e18291064a132c00686090c0e07ec28488a5082e237c494842708da1a942788bc70442061c5e4839d09aa0e74216845b13d2109227dd06b09f514261ad835718750fb6012802f006a03ac1f6835706b630ea283c3b911be229428045058f562f0a281c3a509051406186835689ff287c1ab835b18750c8e19184fd92c225ac1ab4493892641d227dc49320e513e65c88ba688c320c4415883b08c22f0a273c4e70c7d134624d84d109e31bec38686ec89df15c410f4147825a051c236818f03ca12a40ed44ed849e308c12544eb835606ec46d44e9898e1384418883b1786063c12544e798b21902268c5e50be218fa257c39d0859059637681650dd511e682f84af20c104fe09f8478899b05d40b486e888f3133411a41b5978611e43b183c481d706d4075859b1466009c01284d1107614fc24d44e1946e14fc24d44d1946603ac2cd84c7049e308c12541778b6a15a20b7c17702de1ba21f9ca1513fe0d621e6c3ed08ea28541ac429d887a11d423581d2836b00c40198035004e009400182371782020407381b507e62f240e6cbcb087a07340cd824a839b2f2c21588030d9a07ec3768165145e2f2c265829d022a0e945e384cb053a2f2c19e88830442051c24c83cd061a2f0c41181cc899b0a740e288da8903171c452860b11be04d41dc41158ad6045411a887d135d102e24e848487e706d45e080e701022f2401a8033004a00bc5e58031087a009c2158003046e2f1c1d883f3145e200c366840b0c12181c0fd86ed0b7e0594233833d10fa220c213822102920f345e188230f550fce0cd824a879b2f2c25d841c867b2f2c4d789a9063a0e642408c25091106d60208031004e00bc01280351782020407381b50066011411b833d17922f1c00183d509c2139c1258c23049d0cf65e48bc10102039c0138025067a28bc0188033005e00d401380250006200c1f686cd07e62f1c1c883d503f61bb40b284d10c12181c3f4846708660e7421684cd07990cf61258c23049d0cee19d8c350679139e5178bc707aa132c00188030d9a07ec3768165053a10cc43e8883046a131409a85770ad6182c20f8221025a051c1ce847309520af41c88389085e0f74220840f17aa1fa412c83c5031e076220cc4931d363a5c7568eab1d763ae47648ec7056a0cc47738ee51dea3bcc7818f011e1e3a4c7868f211d523c747478f351d6e3cc47528f4b1d8a3d1c75a832d1ec63b0c7718f7706563bc47c58edf1dfe3e847778f0b1f6a3bf478c8fc71e123cb47ea8f151e863f8c7948f5f1fe63cfc7b990031eb63e1c80a8f6f1f3a40947c18fb120623e647e2903d1f5a3f4c8238fc31fc241447e88ff11fbe3ffc7f790111ff64084806902d203a40ec81590452072413c821905d209a419482c8418853b04fc14e44e1945e17fc1c884e10496308c12744e5846a0ee4451885f11c113864ff86cd09a21bb226fc7290cfe1bca26ec72b0e5e2f5a239c27508e5136e80c8415203511ce21d840d08a611ca26cd05f0956418226acaf10859134e4928c5d12451346397872b14122854509835908c60c4425f89ad13922f5c5c9882d099f2bbc5d344cd91e223f446f44cb91ba324c46d4493a0de09e483843298e3a1b7c38d432397862dbc19489ad037e))) (q (q (ReplayFast.packedGroup 6 0x2f220a4cbc90762116c211410d821a052411041f1874a10720e3c85f03e206220dac8a50b76237c30586470771067e4d88c67135d06264418189135d05be09f84670c0d05a60da8255178600c401a8027004a05a44188599038d05a611b8255178600940138035006206d4015802301022f0407d8835038e165c5e381f5069e0884441823704aa2f0c0da869f16de00940138035006200bc019802b004602045e080fb106a071c5e381f502de40245178fcb1792406c72f80411c3e37dc6f48d9305d20a846a98cf505320aa415282d505ae0b8c6b08d691aea0a8c6938d3d05be35746b88d8d1b420bc46e4829b04fe37d47038ce7059e33e415f82d11a4a34e416e8d591ada36246ce82ef1b8e0c041848df31c0638747188d311a6a0b646ab8d6b1b0a36641768dc305fe0c1c6f88dff1c3238b47248d7f1b02365c1758dbf05ee0c146f78dfb1c2a38a47228e5d1ce23ac404990691ef61ca423f80451e72006c77b8019002205a43af87630e9a1d9c3c5848d1d1611bc7258e35049a39dc36488a30a0e09ec4d88e571c7e20541318e870d1e1a347058e6d1ca63a847078e831cd20e74239846b1c4a39fc26a89251c7641047278e651cf60e242358f25073a420475e88a31e222f5420784a107ba219c26589ff1f4a0c8a0b4c23704aa2f0c0da869f16de00940138035006200bc019802b004602045e080fb106a071c2cb8bc703ea05bc8048a2f2036397c0208e1f1bee37a46c982e90542354c67a829905520a9416a82d705c635846b48d750546349c69e82df1aba35c46c68da105e2372414d827f1bea381c67382cf19f20afc1688d251a720b746ac8d6d1b1236741778dc706020c246f98e031c3a38c46988d3505b2355c6b58d851b320bb46e182ff060e37c46ff8e191c5a39246bf8d811b2e0bac6df82f7060a37bc6fd8e151c52391472e8e7101263dec394801b1dee01140088e370a021ea471f8803101a203c40a881302d21ef43df8e591d16392c74f86ef1cea39b4283827b1ca61b2c7438e831c1639a4110846f1c1e39fc45189b11c4a38ec7278e651cf6067c5718aef17ae0fac50488de833f2f241c683cd0a1a4104451902921063afc7758fcb03ea3ac4844906920ee11fc7888f391e0a3c9449283eb09f23e941c483231f76132c1908865033e219c7b38ff51fce3b6423c839d08e610642178f8f088213a21a7c7290d9619fc3774323879a14348148eeb211241dc7828a0d142a23047b38fb91db6217423c83b714963f94216842f1fea114c220841917aa0d2c7c7416f978605bc0c08803102a1ea43b3824c838f2f0c5b7869f0f421e8c0e3876702d2093440a81fb03ea2f1a0dac255064608dc0018a33178620c42cc81b48647009c19181f5178d0c8e1e6850d04aa2f0c5b790691ef6397c0208e1f006237dc0138de90056364c17482a1004a354c0118cf505320aa415282d505ae0b8c6b0802f1ad235d41518d271a7a0b7c6ae8d711b1a36841788dc9053609fc6fa8e07006a339c1678cf9057e0b446928d3905ba35646b68d891b3a0bbc6e38301061237cc7018e1d1c6202046988d3505b2355c6b58d851b320bb46e182ff060e37c46ff8e191c5a39246bf8d811b2e0bac6df82f7060a37bc6fd8e151c52391472e8e71046e000c01985071c16383c7128e411cb239b47448bc101f620d47588093211241dc23f8f11008a3ce400d8ef71e0a003c5e48a2f1f962f1c0da85910b2e08d41dc887d1dd60e3479284d3114a228c7d29029091a08841c48e370d961a9471d87a91caa39a474284c9058e200c406880f102a204c3728e8b1d7e392c74f90830cfa09ec7279009076e29347328fe509aa10b42178ff51d024104229844109b60c8c5ea82311cea39ec23b83cd0a1a3bac7e590691ef60d3c4b58fb913620d440e189c71ece3b6c25e447787e63eec26581c310de21ac7c8847689932f0c5b78835145e06d42c883b9046a21f45e48bc7071a134c451848d0b2e088435287a90d960e2404981fb0d061a140a586870dda1cac1ce8473085e110413d8bd504f208c420784a10f9a0f743e8886f09ea132c5ac8a0d142610f41f98b5712d62cb20a0c56b082d04de0a081370c0d11de76c8f67083106d65e18509099206d20a6c14d08ed14265e18b6f037e26b44d382351106051424687a68a0f2f0414580fa8a032f0c0a884cd0f5113be36986850cf913a61a58bd4890312045e444e18c2e189430541479282051a25ecf8f083112062168c43086111ae5e4845b095d108e2168bc8879b412413a904a84ab00940138031099e020401580350046095400183ed079a108c0fa8bc688471b340b28bc71792120457884ae879b0f340fa8bc6879b2f2429f8bc7079a1ca40a8839d09da135414182890e390f365e38bc9097a0f3457884ae879b28cc5e38bc90a7e108a12ac027004a0f34235881508da0952235c025004600ac04083ed006200d40018027178e2f24274828505060a24270858f08d60e7426a446b83ea28cc29f846b084513a60138025079a13b2267c803102a11b412a44bd9466047c27480ef09d9120629f8a33105616e4211847b823e04d4322446d984e0932235c72902a21c72211c39d046a21f421282f308590fb65e0828501f50f36018802f006a000c013802510061b341f68a3308ea0f3441585b91412) (ReplayFast.packedGroup 6 0x15a2271c6431781121631c8bc085df19045e042dd8c762f02154c63d1781039600484e2814b0bbc0528d9d01ba364c6ca8d9f0c9e2f046bf8d831ada0aa46a980bd1aa9029624282dd1afe35f407282dd1afa121405282a91ade355c16c83ed05460b4415f843f059e33945f48ce681cb35a46b680e5055102966a980a51aa913ce0c7828504ad13a67c7802f1f21136670f87311c4113461d4821281ef03dc5e044c9846e229c29e8512897b10d45e4443f887e33e216ec2dd1b0d12be26c9064890f1364831448585ba3622151c2a31a490fb61f68d3487ab02fc0cc83d483c3077460781e085fb3ce417e8f3a87ab08ec18783d488ff39d43db8e7688f72f242228399073a10d223ccf8f137a3e4223bc07f14462f02239cad711c9119e41585330e49118675882891d5d117e7418e851cea39dc7348c2d1cc1111e79c89311e75100e3d08bc28733117c5e3438f97920ed4174c45d08590b7e491888b08090b4e1dc839904690b065a08b3b17ad0ab615d84a907b50a864dc89b517ad0a7e1b1838706bd0a465e1859907890a261448291178620dc5e0429b871a0e3c5e0828d8b3218e213fc1610499036e1d2844307b503462018bc6819f08dc289400b851a111c13f829b054a372415082df05a6002c067829f055a36946c98da71aa60b040688d551b2a178469140d19a5235040688d551aa636546c98d311a66036c30a8bc081a3353c69d8d4d1ac635d40688d8a85a70b4c6ae82e901ba35c216fc2e901ba0b7c6ba8d8d0016369a223c2811be90a367048e07088e0a346fb4447854a3714180830905e30a046f942a585e2111c16e8d8d054a0b7c6bb44479b460b746c38d7d1afe36846ca8c091b250b761528d731ae20b04154c2991ab10a9614c82d31abd0a6616e844708c20a94154843f053111861518d26888f0fb469b443f99ea150467b442b9d7a001c75f441f9dee001477c441d883a2f047e483931f9510767e48a331f95106681a811d206d1046840827d21050b8e844800921150b7e1698d6305c60fb414f8d3e85a70b7c20882a305a510461f68d3a87fb3ba44458eea87f70e741e743ef9cea08c473b43ed9a62143c69943e59b263654331865d04690f560358062877f14941dec9ff09950ede1d382b307c90eb628f86f2873321ac472437d91be239429181ab04690d465058a0517ad0d3e00082b1054d0cf62bb8788865316dc28c8512864b256c2b98568864716d42db822086431c7c0aa810704690c765e0812f028618ea0aac71b02aa1c7a18bc8310d4a1c6a16bcbcb1652326459842d59792116c21b42cd890a2f2a14ecbc10c7a062412ac6490469086605d835a841b0dec119803f01b1081e0d18171050a092a0c9c19300c507ce0518bc0839b104420982328157029c0558212838f0efc1de8212836b10fc2258bd4836328cc5e04189978218f40938638830b125c1d2848a82df081c106805902d308641194151830a07cc5eb413783b62fbc0ef411d888e2f2208cc42f1791045e1d5842e81f703ec086c235000a0dea047c6650cce2f5a040c5730c1101064b783fa806b22a411040338f7a1ee45eb4031877208d442f88e2805f27344e38234805712a419b40278f822f5a012c025179612740cd8bc9074a0c342414025804e2f1c5e48025073a1352012c02300822f1c0128027179200ac040808b0a7e00c45e18831005e1ca434f871d08ba1202017c025004600ac040804101162f1c29f8027006607d40188bc3106200bc19280350006023c08685e501d2289c452847b022904360188bc3004e00bc0128023000600d40198041005602040458bc703ea023c4018815049a1d9c1928bc9046e003408684af099614fc418845d08b60ca435282211146061c48d8a2701d104561dc88de821b16d42c98569082e25c41ab408f864a023c0e940f99c4a38ea049ce75043a39da018c02f006a0094011802b010201040458033064a009c01884cf03a614fc5e381f5036213b40748283107606d439481510e3a2bc4240408f827e13f42cc8b6f145a26b2045c0f9178101060408031006600bc0158045008200d400180270046009411b8169179610ac21e80eb03f6022c1a78151099a0594345868f0d9a13b45e4849903360e9424384830732023c14e846100ea076c0f38bc30b321e8a047cbcb0732066c266815101922f041f68291178614043d1811704421db43b8877509e613dc2c185df011e01d41f782cc811f18241a985da811709540458bcb085610f414e813f08c228cc5e180eb03f616640c4810d178e023c5e5829d01de07345e4408f89a21eac3d0813716f608d427589af09320e7c18e8488811709545e580eb087a2f0407d8bcb085607ec0478189085604fc0fd8bc7145e0c5c08a84cb00ea024c110841f0d061a1c5e4839f08e6125c15e83dd07b6103c22082d717aa022c0468334811f2f2c2158bc30c0e071c3048835012605bc5e38a2f064204dc09382d50442046408e87ab06fa26bc09e8389111609ec5e4808f076211042174321979610ac265823510fa21b4437839f092e120419e830d0b2e122411083e707a90456085811485af01dc03c81d6831304fc2658a2f10be062408f8234811f2f2c5e483b10846100c2298bd5011e066c24342d587fa2f0a0e3c4cb02de28bc0e3425597960c345e381a7075a)) (q (ReplayFast.packedGroup 6 0x28b43204643872a08d443e89b08c832f042cc853f090918fe2b884f48c7b02bc1b6835c8c77092c60a8250820f148c46f81070dd918e65e1869f0f62155a31bc4e318ca0aa231ac5210c92183a319cbc902c204665e48445023118c65e086470b1e13da317cbcb033618b624e84828c57149456b88dc8c532834292857d101e1822313cbc902d6108a13bc25d04ee0942312c8030c3d188e32385770c1918863ff861f8d9a1fea30ec39908b6246a2c4c3b90f7a162228dc51b019d186e36c86d7044118660ae82128c2f2b8c397871e8c2b0a0c12b43219236247c0dd83208c271b5436982208c03147406745ff87460e8410944d188861342255c4ab092e141a2fec261015e063c12b44d1885e306c21b4451874e13421ecc12b08a20aec1568c4107b117ee15782a68beb20945e145f185660a9a2f5c071066d17a624b848a8bcf110c08b45e5807205b429745e194962934110458987d61ee41dc43c19496220c2a742d588862f241ce82d484fb27f413e881107810cae7f58fbf0655161e7ca8fa88aff3dac7c2457b9ed63dfa2bacf3f1ea90b461688f288adf3c54794442b9e2a3cba20fc42b083d15b673d8e8e8ad339ec74a456785ea39922b2ce4f1cc9158e7278e6a85030a0471d404f809e38522b0cdfb1c29157e0278e0e89df37ec707446187fa15fc7cb43fd87fa15ec7c043fd87fa15d47b643fd864e15bc7ab432785ee15b47a042f785a2118479542d187fa0b4417b83271dc10ff61fe8f1685a312fc16885691d4d12fe25785671d2112be20c85651cf9106617a85631ccd0bd617a85611ca10c0e395872d097d0bd6140855f1c790a060a383031c4d051e02782f51c21013e17582811bf900b611b804f0059029e504826d028d018e11d80a700d20694031417792d215c411d87590b2a05da0a0c23b0b120502208c23d149a1da427742998532161a15fc2991b060afc20c8d9a85d70a6417584111b090f361e684ae8b070f342c1450d8a1a160a2efd015204d177680b90248bb7405481245d99fe640122ebcff3200516d67da83308b673e2c7d145b19f1a3e822d7cf8b1f4116b67b08f788b573cd47a545a99e6e3d2a2d3cf371e9916961838f20856b3a6c15a45a39d3a0ad22d0ce731d0d167e7388e868b3b39cc744459b9c8e396a005c00b1c6516360058e308b0f360c17542998b0e0a646ad45879aae35ba171d07905c50c2683b82e2860341e483e42f1a0ee41f2052c0a51c310b3e0528e16801702940058e1c854b0b3c6ff40a58b0e0bc41848301014a0a946e34587859e38122c2c2cf1c010b8e83d82e2892741b424944afa0ba12ba2c1d05b095d121e82c84868b03415c24343cda0660f32286d031079910fe816843e87db40ac1f643319f8e0cc2196cfc5065910767e1850d083a3f42286c50d1fbd15fe7be857b9ed215d67a9856f9e7a15b6793846187fa3c4a183cee7060d0c16772830485ff3b8c17f441f9dbe0bda1fec32708c2107c76e83fd1dd9107e20f8efa88c33c1478342b59d5a0ad2176ceab05d90b6675482d888573a9416843278ad20c9c2158ea308c23aca215c42b1d8115a674685679cf2159673185639c9a158671c855f9c460c0e70682f5850237e2175cd99057d0a0620c828106060bd46dd8d9705d50a061408dec88333604208cd571ad50a8e67382a28667339415142e386660b8c208908685c70b8c847433386661064208908488330b8c84643cd879a411c20c903c879b0f34828443f887e411420c903a887f0f3482743ed87da410c20c903887db0f348264331866210747ea43318a1a3f8a196c32d083a3f4a196c50d1fc10cae195841d1f9d0cae2868fdc860f0c1c19583fd1de90cae20f8f02860f3c147874305860a0c1c1fe8ef2860f107c78043059e0a3c3217fc2ff060a0ff47784305883e3bfa17fcf051e150bde17b82ff07fa3bba17fc41f1df90bde7828f08856b0ad417b84611d750bde2158ec885db0cc417684611d710bb62158ec685b30cb416c84611d6d0b662158ec485a30cac16884611d690b462158ec2859f0b3c18380a51b820bfa167c2811be10afe15f830505ee0bb46de42bf850237ba151c2d907da0a8c16882bf059e10fa2aed03f073241022adca4d0d121d5429640fb8b322f04287859101f505be0b78bc2832708ec03f81928727097c09581de8363156c1c981b08ab7276c1ae411b847a0e8c091811a875b1cb41d6432584760c922acc0bb03460a140b88256865308dc19440818b7e020227cc23b02ed105e11d84168013002427c442d885a2f2226bc60b18c21842224c24d183209421b7c36f04fa112426b409b847e026a244c48917950ffe1ff8bc68aaf1ea45e145558f4a2f0a2a9c7a7178515463d18bc2800f001c424454f8002217213ac27515f5153613c8b888a970014450454984fa135a153c001054d151e00185568a8b08f408d439b84da0e6a2a1c2650d9114c611d80628a5f08dc016440188022f1a204c409178d101e2038bc6880b10145e3415384ca054a21ac435179110be2178bc8886310c45e4452d847a19f2105c20b1785083e1078bc2886f10dc5e4451784fa2e7a28acb2d1795144e5988bca8a2300245d3450b96522f2a284cb331795141e5978bca89fb2cac5e540f381e62f02078c0f11781120e2418bca89ef18fc5e044f58476) (ReplayFast.packedGroup 6 0x20fe1ee83e3025a0474375483d834e1c1a41dc19b107309840ee4837871a0d8205bc0bf0a6102ce05980b7042520d61f685d682af027c0ab875690673e64417c7c51f5a1072029c05300aa0772307c60d18a6183a37fc72d0dfd1d6e3ae875b0441026e00f801d002e05a404d434d9f1e0d347c841099b2a364c0848791178120b65a785169053136c5e345879e7230e479d432b8b0e0caa01ac8ab006920865e08a2709091f0e5e185910f8615562a98c730aa918fe3a585970c7d202e2e085710e96202a028c1d900a2077a40fcbc31cbe11fc7348e7e8f0f14943c3481b96de2f0a04dc37b013505a610b816887ff0c3424e848a810b0ffc04284068e471ca434f872290332f0c27b815f052d205e5e185970eca0f12408c95f12c60882405c9631013165c27a40ab82e6003401c80aa87f712a415c83fa8e031104380445f9d0a117c72f8e6889cf139c5e040ab842602ac29748078a7a1b3c28c80ce8feb0afc35f82348fe31b3c26447ef93fe149430543298d9e0ca2248c15f0aa612444d543f7937a0fda3f6c7c11ffd06ee0dd84d28fcb143c4d347e3904a100a3f0c44507b5083e09281d884172f0c1078bf504151f7e13781d88fb728044fc83368fb30a242ab47d796de2f1c3db8bc28fab111c7a147d386da0c441ac47d18706098406c80708f9f02bc38c42558c8e095202ec1d900ba07723e6c53f05511f2e080810317a91f2641586208ee72b6421845039796125c281477188860ab236ac4990e0d180619f867c8b6b173436a853b0c010fb63b885b486571dcc3b8832a86670ccc1f6441d8ee210722c2c55d0b09107e357841e85ff1abc17f44af8aba0a8c2578e94860b1abc18245a58d5e1692167c55d059d0a962ae82a4809f0a8c2ae804e814b157405242f78aba1abc15182f685a30a8c2ae86af05a1159e2ae82a30acd10662ae82a308310ff615186af0aba0ff2193c2a30aba1abc1938f548abf0a8c2ae855e897f157415184be8f8f0a8c2ae84af1d1d0a062ae82a30501051e2ae82a3028d0bae2ae82a305d503762ae82a301b90bd62ae82a305ea39aa2cdc00b0b351436199850c879b0ccc1e645838666160a21fc333087d17663b985d88baf1dcc2eb432d8ee20cb2198c7711f6e0cc23e2c7731fdd1f063b98ff08f7b16fc2e182208f73284c28b4295898211641c8829501c91ede09c85448f6b08cc0e682b907b91ebe5e48443049a10bc05f80c108a11eae1ce8bc68f5305c40b982128f4f024c741429d9782031c299829c8f370eb428f872d0f351e964ac895b04411e8e5e080a301ed1e86379879b98e21bb23ccce75045e39da3cbc07109520cd23cacbcb0ebe2dbc28547938b2226aa224c26108910cee1b6833a8f2336543278d928f1b354c2de8d548f1705ac14182528f0f203c3754785850a02841284781854615740a384d901f1113622681610eff10bc62384308ef3287c4fa46c389521b0a3bbc2fd1e5a3c4478c47758aa231fc201476f9146229c110458d945e287c074400b8aba16343ba8e0b031a1dbc0054775859e002a0c6c18d1bed1dce5e48fe507563f9a2aecdb7025a36e2199c55d17910a8e151852706651dc67dd8a151f711dbe15280a48edb058422d84388b9f173c29c86008ecf02bc33e437986f20e045ea476186da0d823acc5cb0b9e088232bc657178506ae0e181ab136106ee0e281bb13611d5e01b852e89ef13dc06984848c6b1924290863518be182a3aac64b0c9a2f5a3a8cbc1046a14d414e44f98b2613e23a2c80f0a4a074a3a1c16b051613b23a0cad70d2607ea39fc2b30e39070646f81c111b91c7616482a68ca72f042cc849a8ca3194c3288bd68e33099c0b0824e8e2f2f240b08715888a10ba33dc3b90cf608d2389c7290e1b1a7c16346a987721aa2385c3b9046a21b447246a78d4e2392383c4bb09151c1603f80628e071ca434582c518ae1bca380c43b17a91a4614186908dff1ca411a4689934e1a244d8812f04691bee5b78599134d1be6810902309b6401c80646c380e21b0a37bd00d20390afe73a87bf1ced0a667c18f9881bb0a6406e82be8dcf0ee433446e59e323cb2371d019159a406a0c6ce1f031a3882370c40f07c519d633a8bc28dbf26ec2c789ac8dbb1f0c11a422580da08940f046db85e20c22364ce4b1ca51b1e5e1869f0e4605d428246c597861a7c2ab81750e451b0e09581d88d83126424546bf9cea1f0c73b46bd82560f820afc55302be100a35dc8630a9d1ae613d828f081d068e0d181a504251ade0cb81990425026e03e809a8d6b247c64689208d6702bc1ac836c8d633d9c7b746af9db20af476d46758b2226b40a28552881f103c33a46ad936204bc4d346ab96de1664148815f0aa51a6e3d7869a8d5308d4169886b0d4f315c47146a38a7e2f02350c52d04411a7611a839510fa26ca34dc7b517ad1a667c38f9c8d2f0e345e0469585161a460b5824a8d1f116c21b468990fa26c40e289248d031a041ca89ac8d0f0ee411a887d12491a0663385910c8519f61b683588cf721b4470467998de1bb233bc349046519d62068bd48ce71ecc11a4671850a2f02337c6cb0d9e0882336ce531cd119ae49780b1018a134c29b891f15e210dc56e837c8cd3237c64388e08cc32f2422e8626852f2f042cc89ad037e0a5c27b46578f6616442a946419782)))) (q (q (ReplayFast.packedGroup 6 0x24de4a486809183030435b4869831e1e2a188c3cd090e0c4239ec4d901f113e62b984f88e6f1cdc39e823482430484460453390d20f02271cbc110560c9a117ce75045e39da14ec255053a14cc63284e28c5b04842a240d381a6035c38f413397960c3431640438266054a012c02500850b4616885749143287c45049358a76146a3e0c93704691b6e13d8bd48b031ecc3d8869b126a08d2188c49309f61b6a151c58109f502f61888945017a0a8a3c0c945017a1e022bac3110ae912be05e8945095d16b618885ac89ff0c4427f404f817a013a168c0bd128a0b422b3c0bd128a159a20cc0bd128a10621fec311128a02f43e083fc8abf02f42af44bf817a251425f47c7817a25143e34281817a251414040dd817a037207cc94501f10bd64a280bd05e9166e4a2859a801725140058e471cb9124e4a3849289f7251c27d497586223d624b9c9451c8525c64a28e3e92df0c447ae452f8f7a18fa021c0430a5d12265e584891852120a4b6c35918060d7a4b1c38d01760d5a339c7b10ce5048e09185448ea304ac24c83da864f2f042dc8a2d0c621d4217bc945062202f417b85750b0e0c9a4aec0931cbd25667408e4b0ac9255e1138bd48ad315a416c4953824a23f2468c507194223424a8c12b11f9161e2c38f24928f2f1c83384c320d10c467a783111ea1117e737845e8c1b183462a86108d2f174c2dc869701d108be117822b0465251671a819d1c6d1e9e5e18e611cda1e9a4a1cbcb092e0c342414941815e0dc41ac450397960c3428143df87c6303c1ef4047808e08ca49fc7ed202122b645688af044100fe1bf803e81b70aec06d461982c6186249ec56d083d0b9e15d849707c500fe01f82e6927717144578806927311443d4842e924f0a1405d863a90230e9424c86bc88630474218454f844220442a7492393fe28541af478d81761a420a3c0bd178235f43c8814685d70bac05ecd531aaa1e3405e8bc091db395473488ec92331f1479846bd888a1af2175c2eb01ba1e446bf491797920e9431945cf9156173a30ac16b0c291abe1c3836706b515760b1815d072d118612f819b04fd107629e841c879f08cc15c83ce883b171428d413985b239fc749411b8272046a151c7c1083a157435782a308c23eba16cc7c105b1107e3e0841e85db1f0417645a38f82168a15ac7c105690bde3e082f685a31f0416843278f820c9a48ac497073e0f8a488cb6f0e9a142a487c5bb13fe27d2486c0b9009a14ba485c0bb0b7a19022adc6a50ab5242608e85250381241e5e58b47129a1452232c46509012416094841307c11b26741845f08fe1b223ecc24f08da1f62481c00303990b4e1dc82d30a4619a247ec4a903b10eae1d58bc88e4314dc39048f98f162fec34846c797861b1c63386c491ef21f44db819e82ab14fc415815491df3ce449f8f3a91db024c73f46418c8220c45e042ab8dfe0aaa475c01500220e5a474cbc90d1e305c0a446f18de6315c37846df8dbe190a472c5370e5a1c7a46ccb970ea61f2246bc06d01b11a8630786070baa1a82242c59509091a8640a8250813701b404d4095812a025c36586850d4a1a8210dc21b042a2f52105cbc3042e04cc10545438d161ec4394854291ab0a2441183c291a719c431d48d1979625ac28547c19d42205474f40a58f8202944678e12814b029471648cf9c3e388460f8e0a919b170c28d46a18bc21a82465c30d0cf9227e418889e9193097c05d816109e5231e06b8234918702bc07448c183220ed43db48bf80e209bc45ec1d91842075a45dc599103117d6144825709da063c2fa48b991160b2448d468f87621a3a0f8c1f1179517262e485cd044122ce2b984f49163269c64b89a8914328bc5168357113f02ec5e0489d82d6095a236c46d049d226e1c680e89133097c35b824c8c2b063c30a47fb8b721fea44bc4791f312256394868d0de1224e517835a912301c40ec488f84c202bc126462b90ca18aa446c3b3076a2112444cbc1145a194a443c0bb0e85221673a822b1ced16861268c0104a516762d0859d1cea39dc7368e61185a397a440c9f912aa27d209ac60b026a18222ecc2610336095a284cbcb09fa320c28445d7972e09321f6c3ed0bb10cc619885d885ff0cc42eb42d985b20bfa167c2cf1c591f060528e2e8bb31f042ec487f8f824002183c41d1f2a3eba182c3050d5e0c1c791487b860a3c7a3e2c3051e39107620e87c4865b3ecc1964845817e21120bdc52702f516f605e85bd1781130e5bd84c31785175605e85d51781174e05e85d3178121de13086b704a121d613080af02d6185239fc30b0e7d17ae25485ea8b9f1b3c2e7429d818a0a723d5cbc915e21eac21b444d889a2f22355c6ab178521c61d0873e8783259c1e044d189a22f220abc04d02ad0ca629c83288fe314743f8486f8e9e1a0c369852c85ab0b545e445618b0a158220bc5730b2e105a206c11d08191dd63ba8bc281e72f040458c0101e5219e5a3850690bf2dbc283485d87660ed41094091979210bc211809108a62f5242dc52111c5071e0e382a690b32d0c5e548578bc2145242ac5c710a7208c3af862490a32f24427c443085d1c761d9871c909b3ec4196484b8a7e1c6a424c26304b22f52206c40d07c5211e4a68b6f135921160608212908725345e54841815e0362390c72d0e411c9606b80d30e49) (q (ReplayFast.packedGroup 6 0x10e1198169008508a6250822889f70bac2c28e1302b6395417a84fb01f129965e58b9712aa13f2531c6cd0e051bd62928ad70de927de1b689f689072f2c24c839f09051186506846090b724bc42d49b3883226ca3e3ce610f8d1f7e03387de921b24341094081941a0202530c39d039a1af252fcbc9073a19823ddc7bb0b11283e5e4839d08ba10d22c5cf11126513d62c584f4940f003417d806b0a6125765118a068f0b1d7c2854563888a2f222a6ca0f179106e60e581b90b410b06160854c85b309840c7878481f30bac2c28e1302b613bc07c85631c96106416c895d0ad11db6222876c94bb1ea43a54a5b8a461e82508cad71421296650685250c0d295e094841307b9294e5e58b4314a5276645289d894ab00d4487430190561892139c44104e60c023efc12b0fbd06a6506852514aa218c0d44a558b7e200c30987bd02961baa0d4c1a911b9294e2f084fc845704a411581d686df129c1b749f5904a1d7c3fd482d89fe16ba402ca1f115a27d227bcad510590a5e27b82968a2f201428b4a518dfe1c9a527c6ff0dd913ae275843294971cb43774a49823a10da523c2ef18da0b72521ca0d0a4a132a252cbcb168612923fdc8030ff5217e5e5875f10bd10e60b58438941705b437645179416145a433cbcb0ea6219a041c0870106290a28bcb8d167e145a522c05f03ad290e5e3813b080908a611481d6948328bc1c688188def2f1c80484db0ded15362a68bd682db047421b416782da059a51fc12d07c108a6116822904650e6e081839a947b40a421f428d904a0a322ecc0a10bb128e644589a6842f085c51c4a3b8da2108a0b3c167042528e609481368bb305ac14585d8946f0e9421b4a359cfe0bb219ec7b30679276e3e289da94671484324860a80a301441194a298c9e036250bc2eb142d28962cc8552913b1adc44e439987322f22510cf470b59255e49e847f12ad28664ab856708fe24f250bc56102b5284643988dc91cf21cc4734a0f874a2142499cf25088e15d22c0c9330b01227e1b8896c86cf0d9c1c4835c8c770a2444f863a940f16644d6440b867e102a39dc3950e760a82410c3a7085d1a8e3518820894b178428443738fea000c1174301894a0dca171c30105c526ae4d68c8d135524861dc8920940b2f0c41187470f250c5e5e0853f145a121432083170b91280e0ca83fe936715a44d982d8890b20ac36b861b0b921212466c53d119928060518640853b031414e49fd9f320cb21f2c2bf07c927de051883693d721ec79849e59f360cb2490c53712411e4e5e1869f0f621e4a4e8c3b90d0e14dc35a450598ce1412316c15d0c5915e634f8556811f36540478d9288c315e44dd899682430574090430982c2118460089d085e30bc4184481f92021c6a069c0d304691e4e2828c670c711cd640f898a8e671ccc39a8bd6879b32343c94133826631241e649df9892120a4eec0dd09dd276e79889c99e8e24224cfcf7b0af5264e186840b86d225b21e6c30d08150cce7fe900d204610fc1e682f106660c220eec49d00e207724b9c93d085522265e0853f10622222199c9930666136c80e496f9e2225ba2b1ce4b1ca6158c4cf49719f123e724b7c42b088e266a4acd01d090d255e7258419127a25743e3416f803e01f40b7475d8b7e1d7249ace751cee0fbc4ab47379c3e1cdc71045b7914e16dc49a45a38336223a04ac09d0ec60252055c011001e02aa182c5a306090ad615a83048b4b168c2d24493856a1692180c49306010bc624982f08b5b25bc2d6493992de3dd2484c96f1ee50b3e1678972814b02944b942ed9d320bb246cce2b12e10e1608e838491a324e45e4483f939220fa34bc5c70d2d22ae4688bca883b22ac20e468f8d1e2f2243ac44312111cfe2e888d888cb11945e443fb803e006c1fd45b5831e21d20bdc12d02f50e861d0873e8553150414480df055115b645385b489f713ec4ac441f8ada107a4ecc9f90ef1275e186836d06b11f8e5e185990fc5275624c8482832701ac0c9482d942220b23e3c7c7083d23b673f856889f713ec47644af9ef63e0a14ecbc1018e0a7216cc4af05b1274e2e085c50441274612f819b04a5273e1b6833f06b1249e0c78926939b03e42b1456d8ace024c2b64311887e0ccc188429985320cb24bacf4512e913ee4d98e7e821f36540878d92890f0f341998493090e0c0427d82e293930f8c60583dc938f14dc2a349c190d624a447148b3916608824d9c47f1cc123be477841e935f21fc808425b84b6095a477c9950ad91f0679c8f3b11de1f023eac7d512e926a6796899a934709ec35b8256933f25640498e7e933b3a5c176415b9c5225c208dc15b0235266e7a18974933303e472a499581f215924c9c48709f5264678d8f2c931f3d0c4ba8f6e931b08bc00287f492b3395472f881f1cd225624c5ce9305b1262607c8e551cd112fe25f841e930b148446f498390461c4a4c0c7290d1a1bba2f2c04d013e17923a5c0a104c213ca17ec2fd1e210dce1b985488aeb15bc2ba47498e921d2c1104077849601dc126497f824a15124bec2850176092a4bdc7630a5b1a9429646df945a1b7a34ac0bb0d292516394868b0de51e4e4dd87928ebb1d744a2451f8e5a147c376473d9c161cf24bcc19d0ebe097c126436587120d941ad4947942a27ec1ac49458b2e22ca39ec55f0e79) (ReplayFast.packedGroup 6 0x289c1af411988a204621dec52907791fee3b4882b0ff52b665b7848d0a15206e40d82d68e43239463987208f7f0e3405d830d06c108763df821d1785219e5e5894d10cd2b5615b823295a714fc4188588841314fc1044a2596de289244ec28b1139235e07e88d6959305842364ac19c1613645634aa594d62672364c7a70d9239b4539c74b1cbd261656b84ca925b29cc3764359942a0d6212dc27b04b51f36229845917a91ede6fb87b68e7b1cf42b245a9954a19da28cc5190f4115b62b68f8e8b4f169c2d485871e6119163e68bc089df0bac27745898b3208265168644804f24b44958209004e162215fc2bf0d7e1c2e1dc89850e1511ce560847290b7216c497852115812b1e709815a94ff0e6456142178952085a30fc8230c3d29460348530935312ec5e3497982c202ec4bc88c917851c7e1cc845d0d9a1c7a43cc18f04c20942430ca1f1106269a2a7c87910c2153a3bac8310b321dd24bfce6d1d0525965638ac917ad250e087898c8a871a7c2a149259e4a111c4d448b7943e1a023f1c6cd14a11f5e44686b08f6f392c04984be89cb095440084e48e3725844b2862e81ab035449246b19792116c21146378b32288c0df460b846a19cc2c887ac8c132f0c412859902bd17ce23c86b08ad3159c04985688ba718dc5e0456d94fe3e4203ac0bf00ea03042288bc888eb149423a44e58aee1832124cad70d261e1a11ccbc30ebe1f8a03ac6090492213c38b80af0a4a200c05d8bc1048e250c0608611085e174c11c856d0e361edc03a860d0c92191c18086cd098a05942724075895201d42f981d912a60f4c19f860a8f6f1c6c2548249015e149440180bb17821844123823908ea01d455d81d88e3702ec5e08609048e250c3a983008c471b4c54a46098492213c38b80af0a4a200c05d8bc1048e250c0608481073218445e485d3190a1fdc3f586eb02ca04b43db8609152a188c491871b0cc22f1a38dc53f116e1c6c445813d0a8a2a5a311c56d0a4a200c3118475146615c427282208c131c5c05d8249048e120406080af128632143fb88030a4a1844375812d0f6e1fac5e485d3047223f403a860912461f5c3308bc68faf02ec5e083990492091c29f88b70e36222c09e897f152d1ede5e08943067e15143eb813d0fc61edc5e34acf8a4a1baa427c84f17912b3609287b682ab1ffc3a040d382aa034a565c8ad143e246a562c2210ede1b62561c6d108452b0664488de8a5b19bc2964abf873a2f1a55ecc7b0dd111ee5e4816108f511965e4816b08c92aee096812b03f52ae618685e8956f1adc4474ab58c52203c2be8c6914b128de5e48443146d01be2928740808f01bc0234ab3978214fc51688310b320b72135c26b0a912ac611088830a9d2abe5e186a5104619cc2824a8989d2000c33b4a7d944e2294487424f8512208c1274a4f823a0e6421a4949872a21f44a48a7a8ab315643004a47978e05841ce8445085d283e04a8220940f01c4544407b97962534529406580ca01ec29849df888a283a1aec38906c60d72091c21308a2048a457c88b08490cd615c834906691aee3b786ba819f14f445785c50d9e1464067447d833a11f24cfc82f108f267c7cd447d88fa142a1e6c59113762dbc4a683cd108d0b365e589df0599239e506852515ae239a463c4d7026a231a501cbc9076a108a4ecc30d13ed220651388808d8709bc36149d5920a30cc52b49b393aa2f2a2a8c459081d130e2618bc6825f051409785508a37229c28d49a381261afc5e1494f828604bc4a748b7945e0bcc21246718a8214fc33880f0859f0b3c70f80a5054a37dc60e8e20916b22d443588b7149d2276057889c81f326cc07c492184b2268a36ac1950da913ee1d88a0285030a0427d490d82ce2432466c28114f903160628920890b12145e04869914a0d5a3ddc80310d107ce50f81f2841308243dd41a18342281a180c5b9060120864a489d8851b0a345e046d98db22332099c1331795144e4108bc889fb2f2c2898c9b09f915562aa8bc287e30fc45e54505978614142ab451795b6145a4a7ca47178113de40984f68ebb253c3ae41b1942a06c233bc6771f1d15ae49e893288f711ec5e344f58ad613d2556cbc90846305c21b4aab888610da1b7c26306dd0cb61968f991f362aa623c8f670af5183e323860e954f1c9411a47858f0a2f2a552c26509d12a8e37f82c695431ea421142ef857600aa08fcbc10c8e047c1774a1d902a200c12840a7937e28740534409978e1024609840490d320544344a9f925e151a0f9ca2f145a07cc1ae4a038976280a33bcf91069a19da54ec87d08492a6e15d85ea81c3038406c4a99855e0cda3e7c2890f9d17c62f887a8952f02fc060884508a217c254ac6830f0d1db61ce876c95270db40348336913b098444e4a9185660f723cac79517952a3e40186cd0f352a36366889490bf2f2c5cb89610f2b217c650879494cb2d0c53241c7838e084a308c11d085d182e26b86110c1601d450a833695171b44217489184c212740cd88909513066c24e805c94ff270c4e58bd6928b203c4a243e594320f9449e463593fe18d253ec4fb131529ee50f819e88af287c22b4a799f3620ba53bc1cd178d29d622e8bc694e704d437f42c18d360b02538cb450bc22cd2440c8a5110129be45282d294d7394c3d38e6f0d9112865178a2306b9))) (q (q (ReplayFast.packedGroup 6 0x6461d181908fa7031c3e947778eee2d6a2b0c2eb0ac12de608e844e947328e42034705861e1c1221cc39d08ba10e25bbc8250b72128a241c19b0905056e44580d0809f013c0ad479f8f3e1e744d54b7389fe16c249ccf1112712dc651684249473130c51c84088e8314943a04b6d97962dbc4334b6b914a25b2385c9ff0e152b362cb89a6894714d4324858887032f0c72f847f159909ae22084a3070209aa5b4ca3508fe2b625b2c11d088a1e1a21cc443087129be221811d14dd276e7888f25088e276a537c9f914dd2856568827492733c64492441f883e2d8a272ca1506d2228c31540c98b720324272458790f6161c49c46639b2a198c6c94b5b9e4a27ac5ad4b639e363cb43ea4b6189322412168c44705a12d7673b821d1ce92d6e22389c891031784440495b979211741ce895a937f26fc34d4b59870625b25abc88b086520f61cb8192873f0e7c41e4997968e25344cb4b5593fe0d622b7c56f1edd2c3e7098b0e89cb032c2724b5395a21bb259ace61166a2f0a5a8c99915b12d3e544832a907b0c3441e4b4d9ece272241ec49710792d2e00a840a9693266c49c4b418b4a16ac27f492b941224ac46f4b3f8b8e2e5c215477793d61dda38acf190e292cd64cc8b34934326644e64715955e2cb2174cbc907620ba22b9cbc9074a1c5207ecad715c101f65e0807d01fa03d20b7cbc3002e05ba045c8a301150c9619285731342265a215c96108552cee51585108c8b20ac3224909839a233a233c72d08cd23be5e18e61012623ba3bbc9c90eee242259ace69105f024c09c4401880220ba580c4b709622f5252dcad7112a1bfc52d823482bb24141e7400f9792004c007815d0231298e3e38e4b14d5291678c8a64894f1bfc11a8523094d28ee1d78234930719742bb8606918b11140b1877e90cb1b344c141c5978e0ec40e28bc30976069c55c48478ffe298a3bcca2d0df514062c88554838b22244858b6f1146022c4418967178e0ec421e84970b1a067c4d384d30d5a071428783b90ef204742228897057a231437f884707620c3424b883d05120a2c38986d1090203ac28081fb033a04b455c83e707b9211e42383b103360ffc50e83e714760592423c3dd025a07ec37786d101d51de65e3890b00021dfc0d087a88c331eac390411595ba0452215c9ff0ef1101678d842a8803186442343c1978e1004624840480e701cc522408b90ca0f02023cbc10a7e2c043224029808e00a40454b3388b610da598ca210b0e16b2054c0a90c0117fe10985ff024a0ab2597c4d913ba2652596c9c91212161e2c38f2c9657058412f825695570e7422d8aaa91b31c0421b4693825a1a4c24b80da8daf2b5c567455b8dae156a460c253118213b2467c39d07bd0bae175815b11b2233c2774b29927a13644ca4b27939a04e44c58b2181262c1258ac36d0bd52c4e5e08d7d0f22157a587c15b031a037245fc4a9117d2c365e3845b08112c2e53786a90ad21c8239dc9b90e661cea470c1c3038a2382584c2fb16111e9e3fd87a6961312ec0ca87e480df203c0374b0789de26522c0c5810ce52b7e50f8ade960b397c4ca4b039786208c2014ae18a4a27fc46f4ad9978639840498acd9cd228d2540ca81150e132a06ec0dd02b6236446789dc95632bec5604a179bee136450b4aa58b362a9215ac7810ff616743d382b4809f2bec02749099e92242249ccf49127116b67a485ac90f73d1c49c45a790f6169a557c87b1e651f163e285a694cb1f1479942ed9d020bb24c5ce8113150b3e1678e5692bf0b3c72c400b859e002a052c0a51cad1fee0528e588f03029400545658f0215922b0c7811ca90bae17585608b0b0bac2c240dd81ba15822b4c11d073210da2acc0a10ab1153e2a7822085030a042b445e78bce2f22369c6d30ff51d2656c8bca8a5b1d24296411982322f2235dc8ad1561027604e86ba8e9f1d3c55740f9850203e242acb9710a9225e221889692b72b845e4486192be21824a4ca65179506460c88acc8fa703344a446d592c21f4a0c9c39f0da9031605880c4816b02d40c944f992b613e205cc0b9004911f61d5847c8db3229c36c4b018312034a57fc64f10811de6452877892d316e46bf45e782d6179a31fc9690c7d2bf639886ec954b16745524ac986161ea2133c26715910ad64ce82b4954b2a9415a4afb81ba161257cc33f0b952bde5e18e61012625fa3e3cbc31cbe11fc4bf441988321f1a0c9c30f03252bd64dd812713552bce08e8a948343004c0d04af18a4a20fa576c39902d9255e1b8835a8d13035434447c792ae1f1a575c88515112ba60398136912f047429284ca8fb7238446f82bd0fb518662bf88968247186409144c1810e0f6a072c4c101c905a600f801704c205a4036818f03c1001e406800691032f2c4a68b6f07e117462e88b9711012b9e376812d023a0f6a572c5991446269a570c44502b212f2423cf670afe211a06ac0d512352b7e45289d08eeb1dd45e14add8a4a04d247ec07111f92af64b58bca954317542e3824a9537004c006833f059514b611086830a5925d65508bc88fcb1274351c3b1091515be4cd89750b0e15ba2e5c37f1535164e5e188310d4a0a422a4cbc10b96164c35144f98eca13e2298c0b50fca14c2294cad70cf500ae035802a894f2af4377436b857a238a138c4a704e20dac2a4435f945e) (ReplayFast.packedGroup 6 0x17fe545872082830504110434f86d2110c15d839d119e0ab4092842f086e05cc1f4833f069e00ac2ff436586de0d041b281730d7213b205ecbc9017a2f2c1d2830d0c5d02f605e8bc912862f1a3f7d009174902f65e38f671c1635a46fb84ef1c96177472984d9139a02f404984471e4a3c442c280a50b3a29ac2d285ab09fe2f2451a890509b63d9c4ed84d901263c447fa8e4b167e13ec7d287ef10461fac730899511da40a417190088fdf13ec59f86cd100640a48048fa509b60e7426c809309523fd47b38e4b174a3dbc49c88ed132a398438987ef0b622dec7bd8698920b3d9c7058d691bee13bc72585dd1ca613644e680bd01263a2c09c8bc90b0a02945358a35088e3c94788859d0b4a16ac27f83499ece24e47b78e8b13b613647258905031e0e7429284a906921b44276828511110d264b88289106213b450e8bc106921ca40b286f3023a04b41ed82b3016a1ea24b8c71306912416477858b1ece15fc4ef900909b63fd481484fb070b3dec0c64349831e0e742548ff511120a142768a1d02e605c43f78b090b6225c417f902910fe27f47bd8f82817b2f245238bc9017a0d245e38f67088e3c947888d690b0a392c052859d0bba29ac2d285ab09fe394c72f8e691c1637dc27784d9132a0bb44ed84a910062f0c43286cd073a1fbc2d884db2052222442a8fa510463fd48048f7b120a1a6429b872d0a3e0e145bd4349978e02f41808d7f178622245e486cd10ca200c6fb84a91ece0e7426d8f7b0fde0d248044943873a1c5a482cff5106a40242ed8e4b1ef61a644268b7b127e2c7481083110dee3fec4198f831ede24e447687f5131a21f408787791afe03e23f7c4e91512147c08e8904890f2394527851e869335a42c28e4b014a17745358e531cbe39a470584ef09b2265417689db088e3c94788859d0b4a16ac27f85b31786214c2df902910aa3e9436688231fea1a644268b7b087e07147c18ac51ede1a9449c82c711da03e439689428307392c5938348817b2f245758e8b179202f48148183178e136c1ce86d1178622245b78f671c9635a42ee8e5309b2382c6fb84ef164e24e47b78e5f132a14942c280a514d626744ed84471e4a3c442ce85a50b5613fc7fa90090e363e944f789ff17162e4464e89e7090e3dec25c85b31f06277c17f85db121e162c2bd89e5127e408418886f71ff60c1c2b684e9103a1c4a0c1cbc7178622245e480bd09da0a3c13d82891ece111c7928f111ad2161472580a50b3a177453585a50b5613fc745899d13b6382c6fb84ef09b2394c59389391ede40a45e18b6f1cbe392c26c89950a4a3fd47b3871b1f4a27bc4ff8b8b172232744f989e709722ea41ce8bc309523e3c7c8856d068a0d2c40687010fde24140c1857915112ea62d8897105fe3dec33a8f832012136c2ed89ff073a14947fa89fd127e21fc81080eb06221bdc7fd83070af6162c49e8b5d15be293c08a4aeb978e0e7438b490f927a2eb43fa86371afd1c6e26d8f7b20123fd472585b31f0620d44ef85db109a24fc81083110dee3fec4198b2916ba2baa05ecbc90e363d9c7258d690bba394c74584d91c1637dc2778b271cbe40a42c280a514d626742238f251e2216742d285ab09fe02f44528fa5069102f67459029179202f238dc717073a2f1a1a4cf7b069102f67b38e4b1ad2177472984d91c1637dc2778b2712723dbc72f89951e223c942c280a514d626744ed8bc3088e16742d285ab09fe3fd45e39009073a136c4448f7b0b663e0c4ef82ff0bb60d247d2871b143e243c6bf8487175a162c2bd89e5127e408418886f71ff60c1c27485a916ba043c05e448793fe19aa1a4cf6713b624e47b78f8313be2f1c26d90091fea392c5d4884d175e3e3c7c8893f00060d24810822f090d2ebe7b389db12723dbc4ef8bc709b640247fa8e4b17522134274893f1ef62d748108486975b392c49e894308312eae7c182ff13fa21fa5d4c971109a12bc21f4ba79afe0f92171cf6705c52e967bd85b31f06277c5bd45dd8b0a2b021fec84d066217744d7850d20420ff41784ba3927614b2488cbcb12c22442483cbcb16de241a5d0c103178121fe8048bc71fea136c43f40e5871603925cfc2a305e10b8e7928f7b05c52e764458958959b1a7c3ec42e39e322d6c79682e31ede111c4cd495996de2b32199c5df066510fe49f9021087e16c441988351ff6177480689589737111c43d4b99888e28825cac343068e2f52243c43f178e136c80485b31652121a5c3c9af170d2ca67b38a790af62ca42c54b8f97962d7c4334b8983ce101a5c3c5db0665121e41a8ffb0bb61bdc2434b859ef60b8a5c1c5b112e22dea0c6c5b30af60bfc4f2887e809f03740c6804e97033c9422385aa96ff06fc11a46fb91061bea171c5b31f0620d43c085db109a143449f82e320420ff25bec69916f720d4426887f8bb624fc286902105e20ff621f82a2817b0ff47cd80bc860f3e6418345dd90fe1772555c87f20251fb63f685dc93bf3e247cf45b39f0e16ca3c0cf871f3d167e3c0859e8b37166c2cf459d8f021672005c00b0b391436829850c8b07414c2c142a3a0a60a8a46ccb971795231646c8bc88e7726d439d40a9802602a20acc15913bd19164628bc88ac319145e0409d8132027217ac56105e91dfe18585fa88971dfc5e443a395562f22138c44b04e1)) (q (ReplayFast.packedGroup 6 0xaae1558bc8831b06345e342aba05202f40a28f671ad20aac1b482bf17821e444448e611ef6161472580a50bba29ac745899d1ca6382c6fb84ef09b22c9c5ad8f2506d20afc6be841916c63dbc04982d10afe277c5528b8109fe3e945e384fb178e40242d9857b109a0cc453c83fd135e406480d86e30666106c5a742d19e4a0b4215fc18f12fa02d4564896c85572f0c444814506d202ec4b68bc715360c2c3d484430895094e221844a844f24ec50742199276149456b88a513fe07ec34684210b8204520c6d009066505160a28bc88307032c0588bc316de11bc2c88675191a12420a2c14502c211142258bc6828b02f456b8525028a24ec4ff88a5077e2b843158a8114ce2a140fd8815101a204c0c689810da219bc0c1819b0b42094c1448549044e2f0a0c1c1831786063c36888a5178e0e740c8897d08da2f0453f8355108a2a5c29f8a271171063629280bd15ae05144ff8a8103f62054452862b12761c2c0a08bc3031e047c14280bb04a1060e24684270775047e5e0853f0b76289c08f4141812a05020a2c0bd0306066c1d28ab9044e2f0c04a818d0ede229c10c81450c1e2f1c3688a8b096212dc03b8700828b2f0c3b2809503360e9455c84c3061a149456b860f08de165c450843d135615540df8a81028a0aaa0c6c183044e071405e818d0da21b3c3378bc3038a123404a819b074a2ae4261852515ae183c237859701d626ac2aa81fb099a23840a28a871475063605e8f671c9635a42ee8e531d16382c6fb84ef09b22c9c49c8f6f0b0a0294535899d13b62a945c084ff1786397c1a48995127a162c2bf89df1f4a21347458bc3069213647258e5f132a24f42c5818d0a4a2b5c4c083af1ece2f1c80490291ef613a42d9857b16520cac1988b86844f13ec5e3418d8a6e0b8a0c1cfa51ece392c6b485dd1ca63a2c7058df709de136459389391ede0ebc2c280a514d626744ed8aa5170213fc81481830da2089c049818f12fa40240c688891cc1089e7458bc31cbe086424090291f4a392c5e390090896114c22c818d088224d20c1c2bf1ece392c6b485dd1ca63a2c7058df709de136459389391ede149405e8ad70b0a0294535899d13b62a945c084ff1302060c0499029114e3e9426c83af1d16392c5e39009031a398404a834f0ede23ec47f846f12b1060e81483af0306402210cc36311120e2410c41839cbe2f0c7d28f6712723dbc26c89db1c96063473a8e7707de089c4448fa5017603a41c8838903061c0430c42bfa0523e947b38e4b1ad217747298e8b1c1637dc27784d9164e24e47b78585014a29ac4ce89db154a2e0427f80bd20120afc0c78e4b017a3a2c7b38d690b0a02942ee8aa514d626745c084ff13b6382c6fb84ef1ca6136459389391ede3e9480482bf178e0ebc1af86d118f20e1215fc4d9075e2f0c72f82bf031a31e41a443af89b62f1a1c2cfa51ece392c6b485dd1ca63a2c7058df709de136459389391ede16140528a6b133a276c5528b8109fe02f415f809312fa06344448e60857f149456b84d91786397c0c68b5d0d7e0afc33d83b90a6e0ebc2a38a870bf207ea1afc09309b6149456b89811f4a13647458e4b031a39841a78c5d03060b8e292885b0f361cb449782e2831b26540c6434f89b63e9439081839ef613a42d98f830d32060a1a4c52515ae260435f82bf0cf60ee429b879b0e5a0b8e2fc8546831b3d9c49e858b0afe277c7bd85b316520ff20c1c83307f902f60c180bd033a140c5e4418383062cfc5e48bc70306200c0c68443073a0ab4292812515760e7403a834102e618420c6c183167e2f240c68bc7073a1c5a0c6ce4b1ad217747298585014a29ac05e81830ebe2b647b3859d060a2e0427f876b190a40a43b48bc9158a07147888bc3012639847348e0b1bee13bc26c899511da3e940c641839792060c1a78bc68307060c5e4418d9fea2f1c80484db05c5060e0c1860f031a060e05e819d04fe0d240c1839f178d060e05e819d04fe0d240e280bd1786067413f8349163e40a46b4848d12763e940c1427f84be09fa1a4cf671c9635a42ee8e531c1637dc2778e8b09b22c9c2c280a514d626745528b8109fe0d7c5e3834886bf0d7c7d290291ece392c6b485dd1ca6382c6fb84ef1d16136459389391ede16140528a6b133a276c5528b8109fe02f45e18e5f132a0e121afd0291ece392c6b485dd1ca6382c6fb84ef1d1613645938585014a29ac4ce8aa5170213fc1af8bc706910e1649d848d114a3d9c50f888309a624a449787f5127a162c2bf89df178e136c7fa8f6720120e121afcd691cbe2f1c7058df709de13647258f670bba394c7458b2712723dbc2c280a514d626744ed8aa5170213fc38d41839c9617747298f670b0a02947458aa514d626745c084ff09b2382c6fb84ef1cbe060a05ec0bd00ea25c405e8bc901762f0429f8369018202fc2218451055a1eac0928845067e1dfc1af88ae92e32f2405e818d0c1f242c5e384fb1785063681484d91ad202ec05f80c1178211443c887171bee063208fcbc1023e183a0c6cf670b0a392c05285dd14d63a2c4ce89db1ca6382c05d8d7d0abe2c9c49c8f6f0832162c2bf89df154a2e0427f8ff5178e402426d8f7b031902f605e8bc880570c3c01549059ece2e947b78447133502f605e834f178d18be221839d055a04941a081730895) (ReplayFast.packedGroup 6 0x204562886b09be231c376416f817a036c5e38f7b10560b5c2618d7f1ad2161472580a50bba29ac2ce8e5315b20c145c08e611cd22f0c0499029179202f406d8f251c16063c464820b1bee1364277899511da27ac5cc816f173624e45b18271097d021e222808682df11e42d7900909b63fd434c8b7b167e3e92090c39d000629840e6851f075a047451f4087978604841ce819510221d4425d819316c220f4043816f0aba02e411942ad82e2280a155c173018213b214cc171032106f605f81bc84e3110c084810f15aa24220dec8450f52064206dc0db1791047e33883f481b72f1c06d8889178613ec7bd80bd08f23c946b485851c9602942ee8a6b1d16267406d88891786024c7298e611cd235f47058bc10f22157c13888ed13d624f478d8f2d0faa2e6c34c8aa517022e642d7818f037a0a644fd9029089a37dc26c811f05a23dc47c189fd066221fc2928ad7114a239c1dc868d130207ec36888150f5d0a6605e8f7b01b62f044448bc31d1635a47258d7d1cc2382c3c8855f04e2024c49e84791e4a161405285dd14d626747298e6911da27ac5528b81173216bc78d8f2d0faa2e6c34c81bd089a13643c890091f4a02f423c8f251ad2161472580a50bba29ac745899d0126394c7348e0b0abe09c447689eb127a3c6c79687d517361a645528b81173216bc6fb82d11ee23e0c81482e284a7110c1ce82ad0f56213c092842502e6222c1a0833f152d06f623c858b1ee23e0c4fe833120520c0c43f40db978e02f412981bd1326036c1a284fb1785036e12981bd0762127406d8125053206f41298993017a0f343e982aa85332f0c584817310a106f61298309017a06f42928a0d114a270449d83030762066c24e80bb09f607145e183cd082e1bfc33782210d4a0b1c1448a1d0dda1bcc26f811d025a0ee41b583da837b3dec05e84791e4a35a42c28e4b014a17745358e8b133a394c129830909b2382c6fb84ef164e27ac5528b81173216bc1818ff512722e6c34c82ff09b60ec40cd849d129a3e9405d84fb07fe21345e18e5f09861fb44ca9029037a2f0c72f8fa506063fd426c894d08f23dec70582991ad2163407488f701de2e9a14cc58b1ee23e0c4198ffb15561be418886f6837b094415f893d1cea2d743cc8885037a1ed4001829917590afe2c58f711f0620cc7fd8aab0df20c4437b42998dbe35fa129c299017a253405d836f06d2094c5e180b5031e0a144648295040e25f415f82510da205cc3d4881504b20cfc42e82af06c20e241aa8b43114a2b5c43988e7112a11841dc43558952110c3704345882e0254166c227115a14ca129c0bd129a02ec14c858d11ee0f34155808b04a6105c1134253853202ec1658a9b06161ea412942ab817612a4221839d05760f6415683e30f56213c09681250da205cc29286ff0dde0d94379816d15be20541f487130efe0a2435b825085333dec05e8479088e35a42c28e4b014a17747458aa514d626745c08f251e22246451085af1ca6382c14c80bd060602f41669029079a1f4c39b88a5082e287c5b780bb141a2534745839d1276149437f89430556397c05a818f050a25f450e86d10f5219ac3798001068a190a155cff51ef602f423c84471ad2161472580a50bba2a94535899d17023c947888919144216bc7298e0b1bee0aac277858b164e24e45cd8f710d322eaa14ccbc31cc2024c4648e69027237dc49c84d9060613bc5cd90291fea23bc34c858b05fe3dc414c887e868b19fc11042cd817a0c0c7d28f7b017a11e46b4902909b20b344a18df6860721cc56b8a42859b111c2c28e4b014a17747458aa514d626745c08f251e22246451085af1fea20d47298e0b09de2c9c49c8b9b0d32213443f40bd817a2f2c0cd849d061a0b345e340bd817a2f220a2c5b91056082205ec145167e02f45e342098b1e191c10442f78f220bda138c4d9132906367fe8aab0319096e36c808b098a200c366852515ae1b5c34287bd158a11bc27a8a5b10da132c03a83f28217137416340bd828a02f403a810b03360c3427d83b10fca2f0c25b84b111120d240b0827104b5042e0858161088a112a085c303028a2f04415853f145a126c28783d5017a01d408582cb06161ea41a2425b84b60d740dac1b50f9a10d2181c303148d0d3e7b78ba48607051403a80bd069e02d408582cb06161ea41a2410b8d9a200c54786d901162b5c29286d7098a2a343d086850e561cbc23782210f7a13d411a83b910fa21b446d858d142628241f9830308c622ac08589b1172618344e28150869f01d41a4cbc3012a2dbc3af88230d9a200c36c808b030611bc1108a5b0b2e16340df4145979205145e5819b0a050d165e4839d10a10cce08786630b510b8e41984db07f90aae7058d691bee13bc26c8e4b132a243c06383e51afe16ec41884a283933e3c7c8834506961f320a2c14503922f0429f8bc906d20aac0b98bc70576110c1ce87ab005623443bf888b16e10aae5e48bc70886112a0e4c14517920dbc1b480bb0556063c142897d016a081c12881730f52096419f836107220e240e48bc685570aac0a280bd1792258450f893b17862f1c04a8b6f066605cc0b8833f05c608ec0358227110606642984333828a2f245e3844308950b8e0b987a910ba00043bf8b9d04410726254844305de103c0e483b685570514155844d178d))))) (q (q (q (ReplayFast.packedGroup 6 0xc344b18ad70a4a2f1c0a486d11302229449d84e502821c2a244c3031ecd121e40a88030b41120e5e180931cc2392c6b48d7d0aca25cc3ea447794ca2cb205ecff510521f0405e446181661d0a228c4d1073a2f2221ac19d031e066c40d4427867e0da41b04421824a065c2a2441b945a259c37d43d985760f6220cc39d0ee10ffe5e18b6f08de060c5bf43fd944a2f0a1f9c5bb08550fc65e188230db20f8a035c06b14be2f1a1f7c6490a6a2a7a1f2c3a509110cbe186832f12d90d8e1c4836287c72f0c110875b0d4a14121dbc48317950e164b08b6f12b9010e010873100850d161688bc2853f110c48441db846e11ba0c3ca2312c229520b2c0a50b3904fe1cc84bc81f31bfc1b540db86661a62035cbc700d62f2c03cc19b026501ae7258d690b0a02942ee8a6b01022f245e384d91c1604fc3b68df7070a1e441b28d7d05ea036c17680f90b3a0c142d3845b073a05b41d08fa50a4a12a41d182ad086e0dbc7888845088210ec0cc830f00d60f5478c80e9053e076c2878aaf166228bc1c58f7b126a086c5e18e5f10622dbc16884bf2012194c1db85390fca2c04237825900f20d14128413f978e2f2404083850a4a27fc1f18187053216ec1ce845b074618cc1d08845158605b41b781e507aa28cc0e98165125a143c23b813f09d50f8e5e58483062a0c4c3d4846a830f02045e48bc7070a173c4ff8525073a116c1d183a10d6205b43d4823b178625845b782d1006a088446e818715c90f661b4802a870b2f1c5e4808117820d941c2846b074202d43d4438581022f245e383d917862f045e48bc7073a020422d84a90a4a0e140b8817312c22dbc1d080bb067e05b43d4883700d60f541b4850f114a287c3ed88f3134d0f665e58483062a0c4c3d4846a876f136c7fa9029074625bc1aa438597922f1c040839d0d610c468048ff51ee23e0c4ef884d127e408418886f71ff620cc5548a7886df1ea4240436b95ce1bc21b2c0bb071a03a21b1c36306c10d7e0c780b50f5225f20f2c18f095207921abc58f09cd07962678a1d0f5201ac1ea81e503b50d562c385b316f62e942f98698868b2f0c03a85b90ebe29041ab42f789ba2d4c5eb42e3873a116c55641db83b6078440a8aba85a31d8c2c942539ad22f046be82f6841335a427780db124e37da06dcd69162502f64e48b7c810302045e381330102066c5e5409d92960272040c0bd01b6020412982090eba2dbc4a68a0d10462f240e2861b158a1a9416388650e5a0f3434086a911fe207a104c0db010202f45b7894d10460b442dc8b770b3228b410488650d390b4605e80db01021b643ae816f0d9a2f2406d8081104602f46bf8253178e2cfc7d28b6f129a11e42238f251ad2161472580a50bba29ac2ce8f110b4a16ac8148e531c163fd41ce84db1ef60f341718df709b2200c43284ef05a240244e6817302e20bb448c8a210b5e2dec34c887b12720cfc07c866311421a02176ca3516420bb2171c161088a10ba168ca0d090e1aa445a861114850afe013857884e31c8411a42538102222406d88551792110c5e3844b02e605c4205416f96862202040cbc9178602045e384fa8103036c0408bc1105616e429f80bd0db225342e98a2d0c961934263859502de2d0c15f8a530bc22e3428a8463134a2b8c5b8416f82de02045e09009178e036c05e84790ba23e947928e4b1ad217747298585014a29ac56c8bc30126398473487911afa1cf447689eb12722e6c2ce830517022e648148bc91c163fd44148b831ee2162c4a184d90f6d05be0408bc101b620ac2dc853f017a25342e9829d145a192c32684c70b2a2f1c0b7844d178d05be40186cd0c2e05bc5cb8b93171a1d542318b3907e2094c2f085190e521b7a129cbc904a505be516894d0a7e1b4c0b78271168613dc23182d107e109c65e48252810302f406d80810ed61da4138894d164a0b8a138c0db010209c415fc7690ed6022c56242719e4a392c6b485dd1ca616140528a6b15b202f406d8bc91cc22f0c0498081068a27ac2ce830517022e643b4876b190a3fd415f89390db22e6c3d28bc7201211e40b78270868b17747298e691c1623b44bc8df709b22c1a171cac5013b220c04e42bf9792110c05e80db01021da43b58c85178625340b78bc708960a640b9840a82df171c4fd8804810302045e18bc9178e13ea040c08101b605bc15f82d18d9a200c53486d6857f3c947258d690bba394c2c280a514d62b645e180931cc239a4705816f1bee13bc26c899511da27ac2ce830517022e6406d80bd1fea11e415f80db167e2f1c5e480bb0c5d0afe49c8b3f17362f1c804827189b616c47d2902904e105be5e188c9179102065e4808117862f1c27d4081817a020418180bd0102036c5e4894917862f1c05d80b505960c2c3d48443089502065e380811ad2161472580a50bba29ac2ce8e5315b20c145c08e611cd22f0c0499029017a036c7928e0b1fea136c0b78df709b213bc4ca88ed13d62e641058fa508f20afc0408bc701b6082c5e480bb0c5d0afe49c8b9b0b624024138cb7b1ef61a62105c5c7172e18920b7cbc311922f22040c08117862f245e384fa810302f40408b4301b61fac27e408181b61fac040408796c63dba040c0db18fa0a245e18bc9017a2f1c1ce816f038a064c475831b010e200c3f487a910a218445218a0d0a4a) (q (ReplayFast.packedGroup 6 0x285c26c81b7036a2674104813f088e3c947458f111ad216140d88a170ff6167424985ab179237dc26c81b7036a267448c8a212052029c7fa8fa500622f2c0bb8ab5178e40247b384db13b62e947b78939037225f43c686d11c1616dc2778b35083614b2104cbc11afe25f43c686d11c163dec6fb8d6909de203c38184471e4a3c442c28a170ff6167424985ab1232288426c8ff517962f1c80484db0412233459a8d951b260ccc3a6865d0b5e02f44838f6684133c4479289191e3224e41aa41b99ad222240a38b34836f04fc2238f251d163c446b485850362285c3fd859d092616ac26c8df720522f240538ff51f4a00c45e58bc30f8e1d34444899d120e1a5448c8f671c1628844ed84ef099e266441a873512723dbc257884d10fd06d66b485850ff6117c104899883632f240b0844508962f1a09fc1b1027e067c5e341b197820d920cfcbc90a4a203c1d0845b073a11ac56182ad02da05cc3758845067e0d643c18744827f2f240078633074e211413f40419ece3c6438a8040820f136c1a740a780de2f242228161178e0e7421740778b7a16ec4694065911a1a42020cf2d120900c65e483a5157200c425d8bc68063010403b80311792041c0328bc30c7e029c0e28b1b0db214b2083cbc9074a2f1c18684970e0e01dc018806500822f243f385bf0fe6029c0e287bd0b862c6c5e183e30efa25ea053cbc9074a029c18684970e0e2f1a053c07700ca2c4458e8031190a2e5c020880117860c3434b882300ea2d54074852509462904270829a80cb2f24281403180620e7c5e3403180ee029c5888b1f00822f0c5e4803100ca2f0c31d863880cb14940328bc1020e0e943458525101e06e403781fb0a862f1c08e81b6820f1b444a24065978620c4355403197922f0c03b80a716222c6c58f8b1d0082067c01888a711461a540e1852d0b2e0194368817102e60e5c4508959037e23ec13840658062010403b8bc9074a1c5c5e180a71622228c58d88a70a5a165c58f85550a4a203c308877d03f500c60188041178606d40cf8bc900ee029c5888b1f017601bc0e180650da210f45e383b90a4a203c0d84065838601bc05d8bc7027d00c60208bc3036a203c5e483a5033e01dc0538b11163e09a44ff82910da205c40b98249038600c40018107078e0474096849705f60f6c22782b30f5202cc0328a768063202c58d8030852311ac5e3403193fe14940188ba284d3067c1b241b5833e0c245e4419f91122f0a06bc57d072a0b12053cbc90a0501de5e3804100ee0c4405385bf0c7e2f0c1cf40a781ae01dc3668311008220040538bc9038a0e9456286230d060c3455c811d15b62b441e384c309760ce43a78bc307e221bc43e882316461eac450819f0a2226fa0c2c6130a36088206bcbc902c20e942b1842e8123022c36c855b08de14bc5624077978e0e7c5e38bc9062201045e1874d014e071403b87b116de242c3c98555051218ec2cb82510cde0b0203bc4db17920ec405384471e4a3a2c7888e5f1ad216140208bc308fe167c24985ab087e17743fd87c7133a24645108e0b06221d340da8ff516de242c44482691bee136427789990e6a3c6449c8587061a061424b84cf08aa12dc7bd90290386123c452858d06c63e9441a80770da202445e1817705a21dba048cd7f01221494407857d129a2964197864301ae0daa048cf671ede12bc7c1884d0fda0a4203bc07701220932247c0410622029c5e481c5036a09a42478d7f1786242c72f843f088e3c947458f111ad2161423f859f092616ac2ee87fb0f8e267448c8a2109b613647058df709de266439a89391e32161c8148f7b099e149440788891fea0ee409f86d1036228344ff8f671f4a3dbc41a9009095e3e0c2ed884d05210b0640a870283872f0c2c887b30aa906c624b8b6f07621a9c25c88df057a047456d891506d6105439586ff10fa070c2698a2b14360b0209fc3b9061a061425b84550a4a0ec403b84b113fe06c41ae89d10e0204fa258c6a711be0af408e891507ce12f2247cbc302ee0b44194822084d30ec40b08445085d06d61d88bc30e9a01bc23d81610c760c340c28455098612dc48588890cae2b7c03b824d06ba09a40da4455891e12c4351443f97922f0c34a888881ef14841f7407f80fe03da188cbc90a050b16435899685233fd46b49009062210fc2ba83331431029e053839f178d070622a843b086d029e5e4830d014e2f0402084dd17861d341c6896312462dbc48b83a5030e116c5e341878a4a203c5e1880b158605b41628a950a3e00d40e086730a0208d2053c04109ba2f241868bc310621d345b7817705a21e4c14883fd0cae2f1c0c3845b0762258c474868f158604744078525159e147c27886ed0ef608d4329872f0f72029c518869a89bb2f2428144718ae211c2268c57f133d12be25789de899f3dec2d944cd80ea185210ec21d0db9131e394868d0d9a1bd225fcbc1144618c2020c9170081096e1b28743010101065e48503008201ac186825a89472f0459f8962808301045e442099ad208240a38491910e382a020c041092213ec5e3449191122f0a020c49100d6221c040804109f62f1a020c3650b9e16ec186849d15ae14945e18831012a2f1c02083b108b61a8c26186371586260429f82550b1112465e4849109f62f1a248c06b1782221c5e180810f7e) (ReplayFast.packedGroup 6 0x29c5a38867171e145c27e8b6703522b44047828101b5046e5e18e5f070211fc5b689191ece40a451089c9018104665e384db20123fd42678b7b0d320d3427484a90241029e0238e611afe01fc5e384db2012012c7928ff51f4a00c478880a6822b012c2238f251e2235a42c281070bba1fec2ce84d91c1637dc277899908be16942d58b511232288473080311796003c7d2807f1fea01ac0239009178e136c8148753060235fc31480a79ece276c053410794be2f1a053c4d9014d01062d9804116f611e434c40db9e223c64792891901b5011e444807f00d6003c02580311796041c5e3815908f62f0429f882b0b7205dc5168b7110fa220c30d8046820f3c446b48585142e1fec2ce87a70b4a37dc0a384d916a21f145e0807f00d62ad47b384ff0096276c7308d7d0f2200c48148bc31fea3e940838e0b050220a449c8f6f0fdd041e5e3845d02d61202025c00f00960e3403a80e881f3050c3528aa6809700c4007807f00d6012c5e580f905c62f1a07ccbc10b721d4c41288470f9201d40748a2f053618fc2cc8b6f052e14e44b38b170a59012e025838d01f1012e007807f00d62f042dc8629001e012c03a816101d20bcc24040bd88b60e74556404b801e2f042dc807f00d600c441590291ece03243c88d7d1cc22f0c7d28f111ad216146fb8847142e01d426c86cd028e1fec3d380e908ca2d442ce85a51ef60e2c1c38e0b0f8a0a7414084ff09d23c642d78aaf017a401c22d839d074211ac21b836f0482110421d8b65061e2f0c3c1821b08ea0844025835881f302ec07440db9ef624941aa40c19ad20bac27789991cd23dec2d9804116f623b434c83330acd029e7bd85b31ad201045bd80db050101fe03f800f00622f2c05380f9012202ec04080c105162cac1a440f99786029c03f80c1801e232414286cd100614940aa87a101021cc45e380b502d604ec22e818b009a217433040a786ca01fe0188bcb001e029c03f816108d62f1a03fc525001e00c45e58ad7100607ec342807e814f2f043668803098e14fc0a284e3145a01fc1dc887d123a104434286fd0de901fe5e085b90a7e022c51684950b2a061201acca10a0d00be185871c801f2f245e3800f00fe003c035803515ae00bc4528ae111e614944ff84b91256287c0188bcb12c2086440a880d1026118c356870b13021b443eb824c80ff0204443807f11122f0a03fc0650cc100be5e3802f001e297c040402f801e01ac03f8bc301263a2c7258d69006a37dc1758e531cc239a409c8585014a29ac4ce8f111e322abc0b284930f8a2cc41818f670e2a133c5e48fa506ca2f043c884831ede12bc42683311ef6119470584d904a62f1c1818f670af63dbc26884af109a2b5c2929029031a0e8423580a706561b440f28f8f1f2226043cd802e814f0e840de407f801e222405d825b179100d65e4816104fe030405f8118801f029c4ff8035101e1494238800f114a03e45e3807f01f2029c2dd8bc1050a17144ff8035101e1494238800f114a12e40188bcb04fa258455086d100ee15dc350865b0cb2050c0938463135501fe56e8bc9073a201c03b86d10cde25f44418bc10c6a14fc10f8a4f16e101de4078703143e22941dc8adf09a6317444183d104421a0c1d6403581f22f1c08d8bc902c21114289884504fd003e0538077001e203c4ff852508e22b745e48bc7073a116c01a845b073a14944ff8437036221d437f400f979218cc1d3800f108a09fa03bc0a70b8a170403b8bc901f216ec5e085bd178e0e3422d839d0a4a203c5e0828513fe06c40b6872d043e0e844c1807f06dd00d64548035086e19bc579407781f201dc05340f980622f2c0538bc30e9a2dbc09f81c31792067c0a586d101f20e745e340f9814e00c45e58bc30e9a04fc0838b6f038603e4292880f0176287c45289ff04960a243c98115149e27420a5c93b101e287c452880b0e060ee44e884d318ba220c1e882211746052c1d640f980622f2c053813f036a1494407806f17862f2c5b7874d0386287c452896113fe27cc48884ab075606dc36887030772134c471887d057a03e20dbca1f114a27fc55082890f260ee44e88a4f11bd06d65e18b6f0e9a070c0cfcbc30c7611ec3c98ade830f2f241ce845b030d04fe5e1813f00622f2c0538bc916de1d345e3839d08b6061e4ff8186827f2f243b68bc6820f22245e140a79d1600c46b48fa5014e0eac5e49029027e37dc0378a17101e149426c8ff5036e06d44ce819f020e02ec4be8207050a1b440b98251067e0d745e3829506be096425482630566103c41f4107888e3c446b485850ff6167424987c51e4a246451084d9178206e455a8f1912722f1c8048f6708ee041a0cfc365027e2f040cf8bc6836f3a2c7888d690b0a04fc50b87fb0b3a124c0378ff509b237dc5e490291f4a00c45e187c7133a1f140db8f25088e222448c86951442382c27789990e6a3c6449c858704923c44745813f09b235a450b8df717922f0c0db88890d2a382c27789990e6a3c642c287fb0f8e267479289191272161c223859d09261f14510803100de40a423c820884933d9c2678f6f106a12bc426887e81af035c11a42099f4a3fd42d8883510fe21347bd8698836f0d944448bc283632f24358845b0da2282a09fc0a707561c5a053c0a71f4a3a2c0188d69027e2f2481481b11bee))) (q (q (ReplayFast.packedGroup 6 0x2f2c20d87488123258416540479ece35a46be8bc10f22013c2c287a7133a0ad42d384ff1cc22f0c7928b5b170a1364023404f809e1772047c3b30cc100c60188080808f107c7b7404189b22cd2018cbc902d60e3c230400f8062063c00740318062066c0074031979201040238bc7178600c41ce847f1ad2161472f859f088e3c947888091014e291c3fc8a1716da023a053c031178611fc6b485851cbe167c02384471e4a3c4438b8a170c52023a048d00917862f2c0238041006202445e384db1fea222459f8fa508fe397c7928f111ad2161405385b9148e40a43fc8d7f1bee285c06d8b6d09b21fec5318e0b1ece13bc4cc838113b60302053cbc31796011c020803101222f1c26d8ff51046281459f8fa51002003c0ce8d690b0a40a40538bc7073a1c5a053cdf7142e036c36684d90c4218a43fd8a631c162e4c5c68f6709de04244cc838113b6133c5bd8f7b0d31023e3fd8a631ece2d02020c00f0336010203fca0d01ad01ee4e9842a8083003c0c78047088e3c947458f1100622f0c23f8d690b0a397c2cf84930b562f2c03f9029179222245e39009008200c45e1800f033a01fc48383ab0e2d01066fb806f142e13647fa87fb14c6136c4ce89191442010401886290b7a01bc007819d17862dbc0e18047082e24ec04740419f4a01ec39a8f191272161c7bd8040811f0e745e188a5011e1e4c2a18415014e01dc33787110e1e115a053c161088a093c0bc844e811f287c45289d1077211ec57080770da2293a03fcbc71792003c80484db073a063c0238f671d1635a42c2808f1bee0bac3fd8bc900fe136403d845f133a276c018806f1fea40a42238f251e22167424985ab09fe203c2928bcb001e06745e1873516de24e40e18f6f174a3e944ff88a5143e052c49d84710da21b2c337888309a624bc1dc821f0f26293c3878aca811f2f240b0844508962f1a03fc00f031e22245e1407b85d6266424884ee808f2f24023800f035e2f1c1d2845b12ea0c4c438404780f6003c0c7836517822f2c018800f17862dbc4188bc70eea116c3b6839d0a4a203c0b684f10ca628bc02380e880f7003c0c78bcb0062003c0ce8bc316de01ec3b68bc680f7061c5e340479792090c3eb4031801e01ac023803100f62f0c0cd885e80f700c4023800f032a2cfc5e5404b979628344a68b4310e601ec01a85bf064900c6007819b008e01ac0c7803101022f2c12382450096065c5e48199178e19841d9890d089605f41a4404b91122f0a018c18f0332091461182470336067444d8bcb17862dbc5e085b90b322f241688bc70d6221740ed8030808f01ac007819d0336063c611804b179201fc0238080806b2f2c01a850a80ff01fc007819d00d6066c0c78bc300962f240cc8c23110e2f2c5b789611792287c0458bc708b603244ff88a510b62f2c59e8b371942142c5c8808f014e1b4420e87130a4a050429440c98a0e0eec5c58b910756029c52487a9077e0af401740a79792116c45280bb13fe10c42928473004e23cc3ec86ad0d3e1c2a047c8a5103a0fac07e407f801e06740cd8bcb031e2f0c5b7804b12c22f042dd88311446166440c404b801e063c5e1804b06ca003c0c788891785012e0408889110e2f22023c88717962f1c5e085bb114a2f240b5845d0cc2223421885f50d5612fc385403181d217d4520400f9792003c0238031167e2f2a023cbc7008e11141ce8161085d011e02584471e4a3c446b48585142e1fec2ce804714c616942d5800f00fe01ac40080311796023c5c98b8d108e1b3408484d91bee2f1c26d900920523fd47d287f90c52036c7b38e0b09fe13bc4cc838113b6133c5bd8f7b0d31011e0238bc7052a01fc035808f001e1fe43148f670096111c7928f111ad2161450b87fb0b3a13646fb803117962f1c053863f01b6382c277899908be16942d584ff0d9a1494423847f073a40a45c68b93008e20047d28f7b020e211c5b786d9019228b42cc8b77083608d42968b17037d041e6bf811913b628d408382f4821314947c78f9109d2270c4e5872d0a6e24bc2a3865f05ed041e6ca8d930212043c254811302221994333815d0e0209e417b40db873a1982053c0a7008e23245e140a79ef6012c2238f251e2235a42c28a170ff616743d385a50b5601fc035808f001e1fe43148f6709fe13646fb8bc32052029c02584471e4a3c446b48585142e1fec2ce87a70b4a16ac03f806b011e003c3fc86291ece13fc26c8525108e37dc5e384db201200c48148ff51f4a036c1ce866081b7382c277899915b2276c2678b7b0d32036c27440a7820e382c27780a713322b62083ca5f178d036e39683ee811f023c2228bc7073a0584217408f801e01fc035803117961d4c02584471e4a3c446b48585020e17743fd859d09b2382c6fb84ef1332117c2d285ab060235fc5e384db2012011c7fa8fa50236003c03f806b10021b340188bcb0ea6012c2238f251e2235a42c281070bba1fec2ce84d91c1637dc277899908be16942d583011afe211c5e3839d008e3e94814808f16da187c7b384ff1ef604644ed8b6905ea3654084810f0952178c0e6815d15e20af444b408f822a012c2238f251e2235a42c281070bba1fec2ce84d91c1637dc277899908be16942d58b511232288473080311796003c7d2807f1fea01ac8048bc709b640a43a983011afe) (ReplayFast.packedGroup 6 0x1a45e18bc1144601dc4aa8bc9178e116c1ce8437088205cc01480e5015e0cfc1d087610f52068c1c38a5104ee143c462840f1472127c25a8b0d03d6222c1fb843280ef2f0c057807704c211b203bcbc305b22f243688bc3015e099c5e08a1f0b7601da046c39d151501a65e18bc9011a018c38289f706161ea408d40639782288c5e48bc708b60394057826b073a0e840598437061e069403480630ec209dc19d850f070e103c380834b16ae2c3208dc0af04c211b2046cbc305b22f1c5e18bc9073a071c4f789e713c227cc0578267178214fc04687f1101e14940bb811b00ee1b4463c866f01ee115c527821e80ef1fc45e08177023601da046cbc9073a09ac05784430576213c3d5843702e605c448d845308b20cfc213888b0efe1ea40d18069152609dc19d849f011a2f520e3cbc305b20fcc5e041bd92321b940bccf7b1692044c06a8178837721f40dd415b82b618720b7c16f178d06e61cc8720836f2f0c3a6867307f906d62cc8b6f0d3905be804816e836337dc59741af943e24da079c5410a7e2e8407941a18a461cb433c81a0835b277409a41a98d9a13a454485230e5a04a4376841316f105be7fa84db02dd069e5b786368343148c525419f90621c4a0cacbc708b60e740d384970976122c47583150165063616c8bc0830f35fc0c2cab11c1637dc26c89dd131105e6426816f906a03f20a3c781028d059652f8bc682bb148c2a3414793fa051a0acc3a5109d055612f81610b41051e17f80fd927e1fb407e4107909a263c0a340fd81fa041c5cf41479f0620cc1988145935e177c06d82f10546050607e83ae827f24fc07e400b859e002a021c95f00150076094801d003207340214135934220bc582898a82673dec09341138d3212bc23c8112824f02f42578f83065904867308bc30126167a08dcbc10c8e0d5a05fc4050add021e23c80be805b3c940434007979200b40038bc70762003c5e1884f02e205cc41e4119872a1ce439d4115888e02f2089cf67131d001e0038888822319cc11a869f0f5903567bd80d4821f268417640438032007402140e588d20a1c07240a9801a02a2084cab115f62c3a083d0210b0503f68108a3c81b740a428640d7944216ca06ac5ad0b65032627f85b2818328842d740bf8b5a16c205ec99b1ee102ce1b78bc8814f05bc5e54091817a2f22040c3e5179500a61568bc8802f006c00b802880cb00445a5404f860a2e02017caa51701001e0038bc3005a2f2427d8bc6800f2f1c00782d5005a2f1c0078bc90762001c18a88eb0f52213a003c02d001e2f1c5e483b1000e110c17382bb005e06bc0d6854d146e05cc1f481c6805f001c5e3802d001e2f241d8844305ce17a41f38a36800f00b40078bc913260194040880b143e013c5b7896112762154349880f0e9a2f1c1d88b45012a00bc53885e1044e0cf435d88ad17162e442a7800111060af437f84d3033611340488a7b062a07b43d4842d0732035434485810a861e244b28a6d103a001c2f786e881232f2422a800113260ec424e87e510c212dc287806b085a168422981cf10920ddc19b406b82e21ea405981a080cb00b45e48bc702d60ba2027c02d178e066c099404786ea00c63de88b2805b00b40078bc700622f1c16a800e80631144040402d801e2f240168bc700620e74427817102e6102a016cbcb167e00b2018c03111122f0c0168bc7001e01d45e4844305320d040b9844a80632f2c016873f178100b65e38047009e00b45e4808102d6117421683b3006100b602780bb00ca203c023802d178e003c5e48443073a14942258a8b02e605c41a089e113e624ec238813500ed01965e3844d001d013e5e08091009e2ad4035404f978e011c02780a70101013e0278bc71792063c0b5845d00ca10b2048c04f031e2f1c007809100d62f2420c81d503960da41ec87af15920bba048c047178e024404080a7801e113403740919792013c0c78bc702d61174032842c809f22245e14047978e0e8c0074041817e2a6a017c095082e0b32016cbcb005a25345e3800f005e01ac5a1804101022f242f386610a1210d40604041978e0e8c007402f979600b45e3800f179211341d18443089605c40b98041001e2f1c22683a31792110c225817302e20e74545802d178200ba020c80f001e110c1ce8a8b0afa102c29289fb08e2181c49d880f129a09f403b865b15ea19645b38b5f05ed00be29f8a2d101e1eac2be833f153a14940e98945128e09542de84d6805b00bc007802d00d601040278bc8805f2f2c016806b00822f1c5e18b6f0e9a070c035800f179211341d18443073a2a2c225817102e6052c205402d9792010405d800f06d22f1c5e5844d012200b40078bcb008202ec0488047009e2f0a016c25b110e020441b845b005e0c3c156835f0f52084c5e186b10ee608dc0168b6f012a0eac23e87490a4e1424243809903f62a0c35d404f850a02ec1b4835f031e0c2c12881cf03a22a62023cbcb16de1d3401a402f855e00ba020cbc7001e029c6b48d7d17821e440278bc7001e11346fb8e8b028e40a48048bcb0192382c4448041008e2f1c007844d00dd011e7fa84db0746011c1f98fa4814f035c0078bc9178228b45e38bcb02d619842f3888d09da0a241418bc30ca614ec04880a681af0e8c040409192d60242064c439179103060328bc2814f)) (q (ReplayFast.packedGroup 6 0x14c003414b96d60e0c26540ef879a1b9a05dc6d10d9a168a035ca8b0295014e1868029033602ec035816917862f242ec83a5136623545b780ef00a6110c54581ae80a700a403581691786066c130806d1792176405d88d501de0c341d28273093220ec11680530676089411f8a0d03262294434836707221c045ea8bc708a610da0c9c6a9018e0b4c11a811d0ad217fa077c71310ca1b442d1406b80d6276203dc713079a03ba035cbc9036e168c36880bb0786064c5e1830d03360e944d98b6f0bb223540e2871303722c7c3b28763091a14f40d7876f0a3a01ac1e683b90d6a15a4334406b82ee01ac073807b0c7906e60c98bc3179217640db85a30da202ec46a8713061a066c1d289b303760e6462e8bc7037a25341e681b90772000c39681cd058e04f435283c1111607043b788ff12b107063598a1f05bd06f60148bc90bb2064c1d2830d033626cc0db8bc316de168c36880bb11aa1c4c0dd8bc718ba12641308b1511220db40ee8a0707ae0f4c0f98b6b0f860f3c00183d083772f0c01485d90b461b4405d88d50e262dbc186819b04c21c841b681dd03e62dac3e1868683732dbc4a688a10d0106be2e58443113e1eac39081ae836f00a40cd826103ba0c34014819b17920e944d9819317861d7c0db8b6f0bb2126413087c311220db44ec8a07025a21941dc81f316d627442698bc718ba21f41e884a70006047456b83ce836f00a40cd86c283270c340c98bc6821b143c2c8810d0f4506c6411871316de1a020d6c0030e2622da0d4c3990845069e5c98aef16ea2cea0d2cbcb16de1e120d0c0d311d90186014807104c2059202ccbcb16861e9442b405780b2015c0eb405b80b601820cfc6b7041e084a0cac0dd1c1613640d641878142235a0c2c0a514d61364563417785662c52030c06103ad05be5ae89a3131a0ee4291872d138d05960cb89528217145c366810a821f392c57d80a5156229ac7058df709b22774087414795f602942ce8ff509b6051c416804f14d62ac406e895b1bed01e679280788223167c2ce847f1c96029203ccf110b5601e207bc9dd01ee35fa083c3b908e503e6144882304a1017e02f8ae881a7382c0d840bf8aba15ca054c991017e0bf44c74091978214fc51683210b1e0c744d5407f872a1954150406992c205da031ca2f143e255a014c029179201fc5e3845b012212041ce86d102da1a2c3c3402980c62f1c03f8bc908b600a4240817300ed018e5e4807f178e116c014848102e6041c5e4807f178e116c24086d1073a02440b681a102e601a45e08831005202bc36a80f900c606544eb81a7036d018e0348b6f179202bc03f86d50e9a2f042cc8831178e116c014836d01520cfc30084a100c6034a083cbcb072e0eda07cc069015e0e541c289ce81a719d4259407f80de2f1c5e48161088a112a03cc6e5088e20b44ed8699020d01be03c806f015e0c3433e407980de2f1c03c807f114a287c034816502222194411874700de2f245e383b1172e25845b7862103760e7c4f1867501a603e203fc16f1792287c03481650222219436688230e8e01bc5e383b1172e03444b08b6f0c4227c40dd8159033e01fa0b7c06f00f22f1a0a5c1b9086d0446088806f00f22f1a0a1c8830cdd044603785a300de02bc46581650da201a45b7874d01a20b640e1814a81a71b445e383b100ff2b7c11a8569034101be0378bc7030e06940de8f111e4a05947058df7054a13645638bc912be01a45e581c10d9211fc0698d7f022228d448c8447008616942d58f7b1f4a21943ff86cd073a01fc3ff874080ff06a4060816f109a1a644ed8f67079a01fc0e38720822329cc0c240d380d22dbc3a68bc9015e059420d839d01a625ac33e40d3945a166443286cd104606fc4d581cb0d9a208c0a18111038e034a0e5cad30b921a94233860a838f293c0d041c19782106c18b839d09a906f65e48443089506965e4817102e6061c0578600830f01a4037882317961d3410540f98e9a2dbc0e183b915be134c527837c81df27e44528b0a81a32f0432080f908361b2c3ac406f82ca382c6fb82a509b22b1c0218e8b17922f1c1ce81a5109e3c442498f25088e16ac0378ff506da136c804895f00d211fc44486c9133a03bc0348bc717920e740d284d5111202bc2c68bcb16de1d344b08187179212041358bc7073a01a4057823f0d5a070c445820712fa11b40fe81f704ba03442a881cd06c6009419f418795be1ec434f82610fb103be7d2896d118606f41858139156e0aac16c80ef1cbe061a0d2c165179205cc0b88bcb015e18040348b6f0da203e43a682d90386052a0cfc17302e20cfc35681c311161c142f840f992c22dbc5e08ab30c82106c4188385033e18dc07c87588347037c06c417792d619f2059c6ff0de101a65e18bc9178e13ec0348177178e02a60548bc908b600a403b8abf02e61ac2054cbcb179202bc22d802917821cfc05489cf002202ca0bbc17717861d2c0348bc702ee2f242258445108e12041cc80af0b1a2f04415853f084a21f41934177979202bc0b981710c0201a459f8bca810307045e4406980d22f2c04085a282b305645e4408197862f240348bcb02e605c41cb8499010101a65e180af00d209842364069979202bc034817102e6273a08dc17102e602bc300406997860b640344077867e27da034cbc30236) (ReplayFast.packedGroup 6 0x8fe05d851483bb02ec28541db817607720ebc0bb03b5073e05d81d6835f02ec0e741a1817606ba0a6c0bb11b104d605d8506807706740c78402806f24647bd8134801f00dc01d800e82273dec0894087810e01d2029c33100a505066fb80dd1c962f0c7308093029a19b40d040b181621b34063880314b5044e223811280a726bc2ef814100a505565608ab1054a35f40aa8df681af3c9478884470dca035a09ace4b026a1b9422380d6841b2f042e486408413030c500415d831e1e2c5e440c19ef6030202fcb49010d014602f80508293099c5e1413f872a046429b892f02b9045e42683ed0191035e5a481128183030406b8479169903f6221843681933fd45e3900909b604fa03acf671ef60322022c045179201d45238df7022e03f470540759792090c003807104d201d41308bc7073a03f470587171bee18044ee81731afa13cc1048bc2822f25a44ee40fd94be2f1a022cf7b04fa3fd407e8f11000e172c55e84a9178e09f45e4839d13aa110c15d88cf07f601c41bf84d904c201d44d08277029201d400382611792110c15d837f178e045c022803e8293397c12c879906e6083443e823f178103f67928919179209e472f8bc3178e0e743308bc709b640247b3866d09b221944ca814911da0324442883515121a6442680fc84fb001c26c89a104fa09de5e18e6104ed09f642f8795157a1d9a13ccbc709b6001c8048bc91ece09e401485b5031e085c223886513922a240648699106a213407e42799cc219b413bc4d9132a024c476426f8cda0962134c26102c9099e41183e284b323b426c8994836b07cc0fb8506827f176c09f805281f7031c06680fa82c7210c51681b481b709842ac405384b2014c06d40cb8196031c0668a2f0c85027e04f81628297052c007419f8052067a0d3c827034d061e1308186837700a40dd414d831e0532131c2611081074e5e181d3179505960148164845b02ec1164169805220e205bc199016d02a60148392805b02a40164121805205a2088c1110241043636f810c84bf010c41041959bee065212cc25905e1097651789e706b5096e3d4888e805300a4003425980a60a8a0d3c1a7179503be0778bca837b06f45e541c383862f2a0d8c1b1179509565b78bca8217042c5e5406980d22f2a0dac1b51795094e1ff8bca8497106c5e5418383062f2a124c3451795091e4ac8bca84872cfc5e5424188562f2a11fc7791795022e0458bca847313e45e5422d92f22f2a113c2391795089623e8bca843f0f345e54219929a2f2a108c5171795083e4fa8bca812b02545e5420b882e2f2a104c8531795081e40b8bca83fb0f145e5400980122f2a0fdc48d179507de5af8bca83e72ce45e541f196322f2a0f6c763179507ae3b28bca83cb29345e541dd971a2f2a0edcb931795075e6428bca839f2e445e541af97162f2a0c6c007005206643ef416d978222ec5e1416b95ae148c2654159843607820a3c6ff0e3d045e0148169039902464018ace8087171c2ea8043033a11240488bc301762f2c5b7888f0da20984128828902e62f1c3898171067e03440d7839d0ec201ec073817707aa1ea2048c5bb1782171c16c406f898a2f2a021c04300de2f0c5b780bb179501be2e385bb0319010e037804313da27cc01480bb0a160eac4278173037501be02189ed13e601bc05d850b012227cc05d89ed0a16045c03780430b8e0eac5e38443151610dc1cc8721109e05cc4f689e90baa1a04389828910ee0ac41ef83e90efd02465e185c70756110c4f689f10baa0b6421b8a8b10f20e641448bc705aa024208bc9ed13e602ec01a406f808627b44f9816b02b2110c08b850a808701bc02140d5867e05da037ca5f178d010e78881cf03b63c940378e4b03ae1b940ed8f25088e3c440e78df7054a2b04705804312be392c53585a50b5601c44f989ed017600d41398ff50a160eac28389f113c61754130852502ca2f1c80484db0b762f046bf810f12322d2406a816d04c201c40b28e4b06da12b415e898703ba295c7b3802b06160cfc4c78f7b0f523e0c05c8677028d05b646e81f502da05cc22c8453067e3dec1b181130b8e24d417f8e8b05b203f472f812701a615aa0ebc1d70b8e3a2a0eec2bd130e17aa0edc9f313da02ec28583ab0a0e00a4130836d00e214940b28bc7095a27c44f1845b0d6205b40b988dd067e0af44c3833683af37dc0ca85bb1afd073e5e38161088a112a06fc03704c20db442080df0552073c5e0416382c600dc070875683ab04ac45f41d38ebe2dbc58140ad82c602b43ab41d18c9e03620e7c0ad006e09bc0388a288093111409584c10d790116022804901b1072e0ca83291afd071e2eb8bca8337066c5e5819d031e00d45b78bc2837709840dd8af8838b0e241cd41c3929a1b7a086c39517821a044d58a2f021907064b08bca81f703ec0df41bd8ebe2dbc28341bb80e205920dcc6d10d9a09320dbc027159906461b98138829b098426688f88293111c4e440eb84c22bfa029c053179102fe2cc895d112626b205dcbc900a72f1c0298007015e06e405d81bb06360c643d481491782168c2dc80eb036e0e94444853f145a15845e1849b135217dc2ca81f1038a2f1c0c8883d046e06a4110884b0c2202fc0a641bb80a60e940cd86c111122f0c25d8bc683730e943308bc6836f0a2441583c280a7)))) (q (q (ReplayFast.packedGroup 6 0x190c2c6401b82e6214200ac007143e090c1308bc304aa22944e881b709a5003e53a8bc7073a189a002c00701423d9c5e48015000a0dec00d89ff0fa23e941b2800f1bee00ac00380a1003627fc2f68bc9053a18145e1808b011207ac059800d004d022600380a1003627fc04586030bda0a74302827d178620240138237012a0882015c08902e602e41178677005629d42404089800e0284130807102ca1802013c007014209845e186b70372132404a8220801f001c050829d0052003c35b86c280472294083401b800e006c18581768037001c002837b00e20db4131852b1792006c1218013002a2f0c011800d0166001c0508bc304c205cc127804304fa2f0c12a88a5178e287c12081a1035e07d433a88df057e0ee2011c00706da01c40508213067e21dc05b80e706c1006e0038bc904fa2f0c12a876706160c3c04480b3006a001c5e18bc90ece0c2c18780b301121ea4002837b00e20db4131852b118628bc1b28fa5002a028413e826104aa008c1278675004e1adc007801b1309009e0038bc304aa2f240508767061e0c2c3d4826106ca230c51780890046093c13e80b30cea2f1c045800506f601c41b682630a563e9400a825b04ae112c3ee87f90fee009c08e88db0356006c06f80ac8167001c0ce827704b5006e0038bc30052001412a827d03560dcc7058e4b1cbe37dc1528185158219b451a800b002a3c442d28ad7014209841bd807106da098c29586ff0166001c7b3801513b62f0c04a80a104c2093c0458f7b000a08dc05c81fb044219dc10385970d321a7c00d8253151e3a2a059c6b70372121c3764023800e00141bd807106da098c5e480a104fa2f0c12a8887051622740ab82770fba1fdc3f580230cea03ec52d4089800e2f243b3830f06161ea41b2800506f601c41b682631f4a00547b382610952067c05c800f045e19dc6fb802b090229d2015cf7b088e3c9472f80291c96166c78882a5014a25fc2d285ab105a2b043368a3513b61a6408b40279786076c0eb86d9004e052200dc4471e4a16ac4ed8b731786402408b807910da0642002c01b002a19dc05980071ef63c44014807117923d9c050827d1c962f0c12a8e5f06da00140ce81970332066c1128135095a09ac15c833505221e5c58a80bf1bee0d0c1a3808906160cfc6bf82a507ba0f7c3d480dd022202940d9843b0cda298c73a85a5146a1f1441681a304863e941b289db0d320a12002c00717920284130802b01d2001c050802b05160a3c13d8bc906da0014014807104fa09845e1825504ee0a040de81a5095a0eac13588fd03c20ae43618865025a1f0c3cb84a7172a10345e340e9802609340b980e9008609020d1c2ab05461b6a074c0070142035614e80e88057001c5e4836d04c2094412b824302e605c414e8213057200aa059c0d50165037e00383b5047a02841308bc301f218b409e8207158902b600380a1053a01c413e8bc304aa163433a8a5b01d2037c05640e9800e01c419f82130c7a039c05b40b3800e00a413088fd025a1b0c15c8071095200145e480a104fa2f0c12a836d00562c5419a830b04ba096c4d687dd0fee164405940d5800e00145e480a104fa2f0c12a819d01aa09143fb87eb0b1a19d4240839914ea2394363823481ab001c0508bc901aa05cc276827b000e0ae45e4826b06da1e5c2408343068e1f345e340d5800e1adc0cb80d480cb0e745994015800e0dfc0388bc9014209840328243002a02ac01c81a3055500560dd80068027001c0098015032e096a071c00704862f0c04a804304fa28bc1a98bc70fe2022c110823b048e217444585fb0d6e096a032c00717920dfc03880a104c2019407480410f52038435b8bc704ae112c07182e504c50386003837f00e22f240508261015600e407042a9800e179444e42a3800e028414784ec84fb001c13e81c10ecd0a861ea87a882932f0c411827704aa154c2cb8148810f3c944f58fa51e22111c3728b49010e044c08b42718d9a2f0c43282430433001c2218219014609544ab87ab043e032c138429f806e045a14ec00700220054300417582ea286c48988f5142a00ca14dcbc3104a09dc12a8a2d0c1216645bb8252852304ac3f0428794ba001a0a6cb4902990a1601a8116829b044c08b401f803e006c15b829e826704941d4877080a7001c0a682d8805b3d9c0168991095e10040998052836b2d2404340bb817606d2120c0bb0481011605d8044834f02ec0d340ef817603ba0dec0bb0379070e05d81c2836302ec0d8407b817601ec5e541d38176074a02cc0bb00b1095605d8254821702ec0854079817601e2034c0bb00d105e605d817882c702ec0b140d1817603445e541458176051201ac0bb0069012e05d804a84a702ec129424b8176092a0c1c0bb0305092605d8248814f02ec05342478176091a121c0bb0485022e05d808a847302ec11c428381761d22113c0bb044d089605d8224843f02ec10f41a581760692140c0bb0f29086605d8218842302ec108427f81761292107c0bb041d025605d8094841702ec10541c78176071a103c0bb040d09f605d8abc84f302ec16b41fd817607f2004c0bb001107ee05d81fa80df02ec03741f7817607da0f9c0bb03e5070605d81c083e302ec0f841ed817607b213bc0bb07f107ae05d81ea84d302ec42141e581760792133c0bb10b1) (q (ReplayFast.packedGroup 6 0x45e080af178620c412a803b025e112444786d1154500160008bc1178620c413e825504ee089c516824b02da1fe42e685c9029e0a0a000c0070002028414e800700520014094800904c21adc47e40099792000472f80291c960014442859b046e05cc0048bc70896297c322846b0886382c6fb8f251e220b3c152844712fe2b042d2866d0b5628d4043813904b23a2c4ee8d7f04920a6a004c007178600445e48001001a02cc002827d04c2095401a807106da230c04f8ad70a4a00245e381730516221c22e8131009a1f743fb8afd031500268048007001200045e488c301c2111c1b28f251cbe00a47258005110a166c788807104c20db404f8df7054a02944bf85a50b56022c050858d1ece2f0c008800d016605cc11b8fa504ca09f426c82551c162b0412780950cda060c1108a350b2e276c0df825300ea1bfc54780f71d16265412c893d126600b2004c27d178600445e48001001a02cc12a8173046e3e941338059047e2f1c04c8597075619843588014800312a4003800504c200a4038805d00162f24004800110a202845e1824f012a067413289ff0a4a008c49d81828003001c5e4800504c200a4038805d0456002c5e1809504aa06742aa81990f5200042cb80cf0441002e0038029000a0984038807300b6015c094815304460064010822900ba06645e48009000e2f24135807104860284130877107c20f74548811d08760af43d482a30f960de41de80d880130e745e3400597922f1c00280090016003c00d8243003e110c1ce80170d6e0c2c15882a7119e0fa421b401b8886006c0468bc6803f002c221800f001200145e3801f073a2a2c00d401f8016002407180070486004c004800b0142109a00dc00708860dc40508261178625b418587ab04321adc07c8722802f001c005800f08860e745458029003e09cc1b88005014209f41308bc304aa03e412881ad046601b40c381e105b60b8402a83df038a1ae2007c00b000e0aa4443830b04862502005c0070012002c44e803c8017001c0048005014200a47258bc31cbe382c00b800f0512208c41887191d1621dc6bf8df7032a0c2c55880d3021e277401783a71e4a111c0148e4b1c16002c78884930b562914372805f178613647bd821f006e006c452829c8037064c5ae893d0b1602f47c1832d0662149450880c8801f009c0128017088e3c94002827d178609545e3839d043e003c04b80990b2e057c4d5839500d629bc7d2801a801f2f0c002821f04fa003c451876f0cde1a9455188f7120223fc1fa400f800e2f0c0028009004a009c015800f043e028413080431786087c13e86a50d9614141638aa30e261cb4397872b10d623dc43e8929136e152c354820303f20d42021c2210002218c35b81b90e260ee450686a6807b023c5e3402f800e27e45ac402b84fa2f0c12a80590b2e057c4d58873072a05ac4bb4027804a001401380070fe2229c367851d04fa2f0c12a8ad7006a1fe407789810f9e1c4a013c0090fe2003c3fc800700261fc402186b3067d00960038017088e3c9400280291c96382c1678f11014209845e1819d04ee07b40f5822d01f206e474581550ede37dc389802f14c6267448c80c1004a0014045809d03e2003a012c1fb0a3a1fc40e580ef00861b9456b8fa50299005e003800900ee05c42358bc6801f001c007819d014209845e1827704a2004c002800904be0352007c009001e005c00381710142180200bc00504be001a007c005001e097c003400f800e028414e800701422f0c130824f04aa001413c83ab04fa04d40f984ad001e00a400486b712422adc12b81b9051e005c08e8025000e1adc5e1825504fa04d4256802904c2019c0ec812d012100961098421024a04f409b81d30aae143c118870104da0e24079810b15de0fd200bcbc304aa09e41d5842e801f001c0028009014209f40148261178609540b0822d088a04ac127813504f212b41d5818d00921af428986b7113206e4054812300a204f4001803d03a6155c10e817f0a1e032c1078016801305cc004846b178d0026008800d178602cc003800504fa2f0c12a8009135626dc10f800f02e60284130824f178e057c11a80251106027445180c5075606a2012c39d002a06a456f8fa4802b001c0b9823701422f0c130824f178e09540af821f04fa26ac4db823503fa1a9400a844b0f823c9400dc221023a3c445e18a0d0a42011c11c844509963a2c6bf8873005500560038173002208dc050827d04c22f0c12a80ab00c6269c44180470442230410580ed12ad00260038bc30b3235fc2cb8f25001e05cc0088005014209840128027000e2f0c00680110166097c0038bc304aa287c0b98261049e2f1c1ce81a90012087c0d0801b00f6050c00a40279f4a022401380ab04e2255c07688c0804f05cc5e3839d0352001c0b980a1178609841278bc7088e3c440068011016616646bf8597004e1fdc3378e8b011619140154089800e02845e1817304c2093c0068011016600a47258e0b059e2ac45318e5f0cda002c11b827d04aa09fc0ee83ab109e1c5c7888df7021e16944ee87c5010e065412c8e8b1cee05bc4c686cd0f1e1c9202cc27d17860954133805903ca08fa015c0291c96382c00582cf1562298c2d285ab09b237dc08789dd1232030414f4027800e2f0c002821f014209f412a86c50e42) (ReplayFast.packedGroup 5 0x76c10f801d137a26dc013809b0e2604fc5518395020a04f43ce8003039a28e42038a2f040208143d1401d8732004c0038001104609a43cf82c7043e2f1c12a871315461cb400e83b910fa21ac086854b040207fc20a8406804f004c00080071046075c0ed89bb137226d44de809b004e00042cc8a2d178e0e64134813d0d3e28e44818162804f0b1c3998118804b004c011802115c6208c0eb81db17822acc01289b902a21c3403f40259782166413482551355008e0008021178e1c244ad839d0f76149457686ec80430084003801300020824134882304aa1c8438981b1072a28bc4d5879f0a1e047a010c0230026001c00082930412208c10f8bc7052a117409d8021019a099434f87e30a8214fc29e807d004a143c2cb80f5014e03fc1bd810102060e740428083096a1c04484402580260334411821f0d3e1f8c394826904aa073c0eb81db13561eb44da8181006605d445888f115a209d2010c0130002208c10f8bc70526095401080c70a6e1f8c3ce86a5004a004c0058269039e323406288a7114600c2012c8b111161144009800b018e208c29b87e30d4a2f1c22e852313a21dbc11d839d084629240b3830b054e0af40a5402380262f04516853f04d2208c10f824b11ee083435287e28043004c00380011046087c5e3820904d209540e1810d072a190c4d5879f145e143c0788541003a1c9a00fc39d178d004e5e480050002001c0c780af0026223c0b986008037024c00040198052392a00bcf2500172f240028007000202bc3578bc701ca063c130802904e6116c1ce8081086e120410d800b00ce1ea4164840907960f240ef4015800a001c3b3830f0f51004636c806f0095003e45e8000801b001c0ea80008017056400040099f4a00160038001048600a4004826100e2063c47e800507962f2462181e10016071c128842903c62e22002c001000e090c014818f088e00240298d7d04c205747258e8b00e225440ca8e0b059e0424535899d000a3c44522800d1e4a1b945a48aa50b4e06d46fb89dd03c208545e4826b09b23dec068811311de2f1c8048933073a045409384371f060cc40a281c9060e0324244857a801b2f240328bc6800b00040038029031e085c090800900a62f0429f8a2717920aec22187ab114a001449882f9123d001601f8001000e090c1308071031e00240298bc10a7e289c5e480af04a20012005c0af000d002600080070382090c16c8a7d178100160038001178e063c1308029024207840e6839d03c6079c0ad8406800300045e0824900022f045e1883104aa28b42cc827d000a26ac0df800900160a5c125832280171a7c5e14009800e))) (q (q (ReplayFast.packedGroup 4 0x9605780068047001c030801c8043006c00c8001000e39846fb80dd0cda23b42da80d2803b004c51685b90041003e00980250b72001400980070016002400d8019003a076c0eb8f67004600940138d7d00562ac429f882b0c2e2bec0528a6b201200b42ce8f110b4a28b47bd80310cfa0a742238bc700e20db4130828d0ba60744730866d146a00cc0038013005201c47c7856d063e1cac3fe817b001d00ce03c88ed01a600540be844a806302bc003402d8026001c0128a2d004614fc415802b0c2e009c0eb81db0062062401780c303ee01a401640318016004c0128a2d178e20ac29f839d088603f43d58a9d028d00be516858f0ca20b72016c013145a163c4a789ac8057001c2da8000804f00040028007014602d414e8286804b001400380011782028c05a829d050d008e3668012803b008c181801c8047001c0098371015e1fe4030825d004300140008013000e2504057837100e2010414e833f050e00e45e080eb0ac10076014800d002e002400c801b0016001c0028001000637dc15280a515ee3fd4730859b178e402426d85b51c162b043368a35009e0074002800700020a64057839d109e05cc300401d9e22111c48c81790dca09bc4ee8d7d02361d2a001c0130d9a004c0008007004a00841cc8bc7073a008c134882303ae) (ReplayFast.packedGroup 3 0x43a5817301b500365e38bc9073a001c00280af053a0054427400b979200945e08023001604cc00e400b8052005c00c801b0012002c0138e610b3600ac70582cf15ee00946be81090cda28d40278f671792008c00680210eee01d44f58f7b01ae045a011c01b00520064009800b00122f240158025178214fc51680232012022c2428447004e39842cd8e0b059e2bdc6be81090cda28d40278305001e3dec7b3800d008a02c42928ad700f226042744023804a2f045e480228057001c00085b5179100960028001000e00945e4829d016a2972013c4a9000a0004003802500e22f2414e818f02d207a40f782a10bf9)) (q (ReplayFast.packedGroup 2 0xa4003800d1e2237dc15280a51fea2f1c26d800315ee39840008ac10cda28d448c8bc9088e16742d285ab201200140bc8d7d02821b92000c001000e16d45e44003800e000400185b51791000e009800b04ee084413488650d9a2f240d38823000602ec0028bc1156614fc30b802f0586058a002c007000a) (ReplayFast.packedGroup 1 0x5e4800f00160004009808b002100060008bc902c2111400f842e8003006c00c8009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400080a0000000a0002000000004000020086004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400080a0000000a0002000000004000020086004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400080a0000000a0002000000004000020086004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 85, 86, 91, 101, 122, 157, 173, 175, 205, 207, 215, 230, 234] 0x4400080a0000000a0002000000004000020086004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
