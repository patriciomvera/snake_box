import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045e8b9)) (.fork (leaf 0xf21642b855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xba16c2a81d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb8569236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2022043f87d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x122894)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x87)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1de39c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc157b2f4)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21642b819) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11218f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x10e1dd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394668c5)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x103163) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d636c6584b)) (.fork (leaf 0xba1542681d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbd5732e4)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10d1ef)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b616c2581b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61dc39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb4561234)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd45a1246)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3344e88d)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0xc21642b819) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa34c62895)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f897) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0xc21742a84d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba56d236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043c871) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd9dac248)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10f1c5)) (.fork (leaf 0x1b617c2d81b) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c698c7)) (.fork (leaf 0xce18c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x10b13f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd259d338)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1422744681d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc357f23c)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdfdb836e)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21642a849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x108a0f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xce595242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xc217c2d857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x20238460881)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbf57723a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1161ef)) (.fork (leaf 0x15224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdcdb2362)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19231c62889)) (.fork (leaf 0xc21742d84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x112a23)) (.fork (leaf 0x1aa25449815) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb6565234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1021842c851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b42682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be35c4f897)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b855) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10e18d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12222408809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e434859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d6334658c3)) (.fork (leaf 0xba16c2681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x115195) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb956b236)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f861) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b617c2d84b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625449883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb155b2b4)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1aa3144a855)) (.fork (leaf 0xee19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd159b244)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf61cc35863)) (.fork (leaf 0x1131a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xee1a433863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d80a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1121ef)) (.fork (leaf 0x18628c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10d1c7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61dc39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb5563234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x15a29416825)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f88e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3544e895)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xf21642b849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10d18f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea35469895)) (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2844f88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742681d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbc5712e0)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde19c27847)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b616c2981b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x123816)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635469893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc2a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc3d802fe)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13a2444688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21642a819) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcf597242)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466891)) (.fork (leaf 0xc217c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc05792f0)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12681c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11b806)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x10218428821) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee1cc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe35bf37c)) (leaf 0x37c3f8600bf1742d85703e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045e8a1)) (.fork (leaf 0xb215c2a819) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec568ab)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b2354698c5)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc31853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f879) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca33462845)) (.fork (leaf 0x1b61742d81b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16625449883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x116a2b)) (.fork (leaf 0xee1d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xb0d5a2b2)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd0d9a244)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x4e01c)) (.fork (leaf 0x17a2844e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x121892)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1101ef)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4d62234)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1dc33827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd4da2246)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635469893)) (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11f80e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d44e895)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0x1b21842c857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa34c62855)) (.fork (leaf 0xe61ac31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1be2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbbd702de)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe15c27847)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846e8a1)) (.fork (leaf 0xea1cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c69857)) (.fork (leaf 0x1ce19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd2d9e33a)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6704e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f44087d)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe05b924c)) (leaf 0x1141bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce1dc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xced96242)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344668c9)) (.fork (leaf 0xc217c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbfd782ee)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61bc35863) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdd5b324a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 4 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xc21742d81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb6d66234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021842c821) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc758723e)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee35c5b897)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe35bf24e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18e31461883)) (.fork (leaf 0xc21642b849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235469855)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10e1c5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb1d5c2b6)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x5b036)) (.fork (leaf 0x17a2844e88d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15623c45883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdfdb824c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21642a849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c31827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1742681d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c470881)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d88a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x114a27)) (.fork (leaf 0x13224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1111c7)) (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb5d64234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c63857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842e851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc658523e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b43584d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2dc4f897)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11018f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xde19c2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35469855)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10e1e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742a84d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a473867)) (.fork (leaf 0xe618c29833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbcd722e2)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61d439833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10c17b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x123896)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469853)) (.fork (leaf 0xfe17c2b81f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x79072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc4581300)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2b44e88d)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a228448889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021c434851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1be36c6b8d3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122814)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215422815) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe3dc037e)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153e14f82748a9b156c537454986060bf415d4501861a14022a2ca0b13e514d6140808701f514ce17486d70e021b3a28fc275158a09ba28ec40307fe0afa28dc1d914c914364fb8a6e8a0722f428143b991f623cc53d43b7876e0ee415d4503917e0b021d2c4cd074a140618382ba823b046c08e82be89ff155c273c3b507660aea1d2c4cd08a20aec166834c87430e941d082ba899b1144259c08901ed025e228809701ed12be1d483a7057512ae1bd8381057d12a676c8ee887c70f8c69f44a587c634f2250c3e31a75127e1f18d3885f30be4629449d85f2314224dc2f9189d125617c8c4c89270be4625433d867a3112248c33d1885123e19e8c4088fb0cf461f447b867a30f21b4c369184d11e61b48c2488ef0da4611447586d23082239c369183d11c60058c1687570eac5e3446f87562f1222fc3ab178511761d58bc0866f0cdc5d3434986922e5a224c34917290d9e1b38b88864f0d9c5c3430596f20c141938b6a887f0c145b3443994c220ca21bca61106110ce52e86e288572984305442794ba180a051ca5f0145108602180f6883729ac283841185ca0db2204c6b10d6629ea1f6c81d12e624ea055c0ab05750fae162863710da18aa1f4cd511aa60b9e1738a6a87c734cc0008d3487bb1e3c3c887930f2a0b0442e885f14f50f260ea8a6482bb297c0ad815c878b299402b8a6a8783022403f43b1973e02645d043af8cae299a1b4cc1b05d2307219ecc391876056e532815b14ce1bbc536433998522ad4615433198aa315c184c19914c90be662382ed18910bde6038c05155e2f7a081c10317e5002e5e5800b06d60eac60082f7176e2f1c5eb800b07560cdc60082f718062fac5f68bdf17a62f141d78bb485ef2fcc5d68aa5175d002e1d883c107562f241b58bbb06d22eac1a48b9d067a0be4184833106720bdc0058ee71dca2cb2005c00b16750bde17b8b4886730ce45a9433186622d82184c30916e10be617c8b80867b0cf45c743c197962f6a1d8c3ab06d60cdc5f78bf117be2f2c5eb8bc717720ebe5d38b9f153e2e82182c30516aa0b0c5ab4305860a2d621d5cbbd05d62efa1b5c33706d22ea219bc36b07560cdc193830516f62df45ba8b6916d62d945ac81cf16ad0eae1b38b8a86d70d245cc436986d20d9c19e8b8c86d30d245cd43679706000c5c2434997220b145c9433d85f20cdc5bf42f986120be45b7430986620c245af433186720cc45a8433986720cf47728ee316550cf60058b3886730bdc5a3433785f20c9c5b642f986120be45ae430986620c245a7433186620cdc7718ee116510cde0058b3686630bdc5a2432785f20c145ad42f986120be45a6430986120c9c7708edf164d0c9e0058b3486130bdc5a1430585f22d2c18283091dba3b6c591430980162cc2182c2f7167d0be617c83051dbe3b74592430580162cca17ccb4105ef297c59e400b94b62cba004c00915da002a17ac00915d6002a179c00915d2002a178c00915ce002a177c00915be002a003c009158e002a002c0051516001a176c0051512001a175c005150e001a001c005150a001a000c0011506000a174c0011502000a162c00114fe000a161c00114fa000a160ca6114ba29da15fca5f14b629d215eca5d14c229ca15dca5b14be29c215cc00b14ae002215aca4900150ace522800a856328ec00542af93b6002a156c92b00150aae493800a855320fc00342a7907a001a152c83b000d0a8e41c8006853b203400142999016000a146c80900050a2e401800a85071bec00342798df2001a128c6f7000d093e37a8006849b1b2c00142418cbe001a113c65b000d088e32c8006843b1874003421b8c36001a10bc619000d085630b80068427185400342118bce000a0e7c5e3000506c600385e1000906be00385df000906b600385dd000906a600385db0009069e00385d90009069600385d7000905e600185d5000105de00185d3000105d600185d1000105ce00185cf000105c600185cd000105be00185cb000105b600485c9001505ae2de800882d316ec00441678b7200220b2c5b70011058e2d9800882bf162400441558b0a00220a1c5830011050623d8008827f11e4004413d85f2001209dc2f5000904e61798004824f0bc4002412585de0012091c2eb000904861748004822f0b14000411585860002088c2c10001042e15f800082130af4000410785760002082c2b90001038e15a800881c30ac400440df855e002206ac1790009034e0bb800481a305d400240bb82e6001205cc171000902de0b78004816b05b400240b382d60012058c169000902be0b38004815b050c00040ab82820002054c13f0001029609e8000813704ec000409181760012042c0b9000901f605b800480f702d400240798166001203bc0b1000901d6057800480e702b4002407181560012036c0a9000901ae03e800080d301e4000406780ee0002032c0730001018e038800080c301b4002405f80d6001202ec0690009016e0318004809b0184002402f80be0012016c05d000900ae0178000805300b4000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x355a23ec6631ac911d63308d7287c70f8c23a86b31a4511d63328d3088bb129422e86b31a4111763328d2e8893128422486b31a3d11263328d2c887f127c21f86b31a3910fe3328d2a87630ec424d83671862123a1d8c33118b90c9e193849508fa11d461743278662316a0d0c45d0c9a0ec42248327087e199a0cfc19f0342034430544ff94de15f427f4631831a19e2315c2c50c6218aa31cc2c50c7218aa03fc2c5010e01fa349ca6d0afa1a4a288c9a70a2229aa31fc0010c7d18ee161863a8bbf0ba42ef46218c4229ba396c2c501120e7403f414585d206440ac81448e570b14315472787ea2b3c1fb43eb8e820faa392c07b00da0fca391c071010a0fca2b0c3f915460fca138c26d157a09c20ddc1b9156606ea2adca6f0ac22b142ad40bd85d602f22afc55f14dd155e2ab8a6e896f12dc536471f8f12299a38ec78514cd1c6e3c38a668e331e0c5334715800e2012389c00110211c4617889dc8e1f25ac536470792ca29b2179c2f314791bf600288408df7258c53646f992d229b22dac2f50b69028e1d780a2858f0004163447f85d20512177c2ef08fd1bde17686fc8deb0b1403f4031858600c20edc1db14c90bee00282fa897312e453644c1898229b225fc4bf14d912f625e8a6c82f70bb40bd452185e214820ebc1d714c901be001806e8d9f0ba436742b7800e0ada1b7c36f14d51bce17a8a4686ef0ddc535436d86da29aa378c9f514dd1bbe4fb8a6e8013002452746e993e229ba371c9f914dd1b764f98a6e8ab3156453745bf858a18aa262c0090b7d11de26284cb14f1117e4e3856f126d0d9e23b845f181e30446038c0505ee047c5f98bf717c62f2c1b3445f8dba117c5e5836717ca2f3422e864d076211241938667087e2d8c5488b648dbb117c5ef8be317960d9a36bc311062e0aea369ca6f14561d3c31646d191ca2c5c47546cd872e14741eb46cb934e2c644d146678cce2dda32dc65b1d591b2632d8eaa88bf117c5fe43b187622e8a326c64d17611b1e0f58a648d8b27244d346c39d0e273474446c19b4a0e0c6d346bf99b61e5c66e46bd9bda23046f746bb869a04941a746b39a3219f468b46b1875e1ab63c08a668d3f03dc55380f48d270b94260468f86aa2a3c1a8468b81b2169c13b41dd83ba2992344ca0313fe29ea342c3b911d51a0e07f8a8f01f51a06285818309d519fe38087090579181651f86048cfb1fec5334679850a09b233ac28504da19ce107820d057519c632a86948b8f171c537466b82a20a3c0db437386e629aa2f5c70b0e1a0af2238c50f0c510e3616185ea86d702b408a82ba86d3299c37587910f090cf6436886905790ce620083fd14f10cde6d2838d1b4d0be64748b1b11c9002e19c866b05f20cf41a48c3706d2002c5e5833717a611c417b8be6801711c417b836b17d62ffc0058c188cd70cc4630433998e631c4335833918c519ae1a48c330922127423cc33118bd0d2623c866b08be2ffc1a4836b17d919ae60a845f17f62fcc6098c071562301222fc34917d22f2c1b3c305179d0d26182833717a90c1622f866b0ce20d241b38667060919c61d88ba48cd719345d9466794d629945ba805916e5199669280071a4d198e6af80051ac119866b688511add197e70c846d1c35197673e84fd1cfd196e754856f1d4d11be76482f51d950eae76880091da50dae19b8bd9075619341b58bb6866f11bc32d83b1066d196e3268bb48cb3055c0f181dc809729940f3804b0a35195e53785990afe27c2326cbad075e2eba322c399059a0f520ecca6f13ee27e443f859883ab29940ea80b103b1190e5378a070e7a27da31fc2df06220b1a31eca6f10d6188231dc5f30bd50e5649d8b1312790e3e1ca838f057d18b653789f1163a27da2aec55d14dd18a617284b68c4f063427a81b88adf28242b78a6e8c4b1a5c11186238d460b02310ca0513f1187e27684f114f118760c1861b829e078c0de461980820402159c11d057e00f4080428b855a0a2c1598a7a8c2f031c06582ba8c2b123424582ba89df13bc2798a788c1f29ac236837684471a5c11186948c1712ac1a74603812a03da300ce5d12ee397a2ffc233153608da2fec29f0bf705fc28f44bb89822adc25d45f993e20e6c1e88a090ada27da2fac88111c917b65328a6b0b9e142c2db836d03aa048c05882be8aff22042bf45e990860af21b8c37114d5179e6478ca48bcb192c3c3459b943e166a2c2c62d0b09178e53281df156e146a2f0c50f06e5177e36c86ce8bbb3a441788e928bb737b42028dee8bb30e6c2ad45d79b9237622eace2505de389a2e6ceb30b99174e56c855e8ba31e2c53345cf94d6142c1b845b38b663af22e6c5b31d75172e4b8896f14f511b62368a6a8b93289450d8a7a8b8f158456185568b8b259c53645c384de2b0413545c194ca12b425181da8b7b1e443c545bb8e0a269a2dcc5a70b61146636e82c082c329ac285837282bb15b42ae40a782ba029c28c81608b6f2994285851a8b673adc1798eb88b63240c48f85ac8b5f1d643ab82bc8b5b211c47445ab8dda29b22cdca2714f516663aa87530579164e38289a683bf077c532458b94ce1e2c58787828b13081413645879042281449b458591021d54315458394ce1d3c51587808aff21fc15e457994d60dd4566837086eb0dd453545778e9e29ba2aac2f30b15) (ReplayFast.packedGroup 6 0xdb24b5c50b0a2e211c4b4c9b51351259e173860e910b2814399c81b126d002e36187330016230c63a400b8762002a361cc2902a230aa237c6c314da221453241a188de01140d049659c1e114c70649639d8e0eaa4afc64f0b7d25565378a2b0a19254e0658285006a03da4a8ca6d05ca253628384b68093062c4854033809200cc018447188e229b24a5cd911b3125064c58989058124d6225845514f124ce0cb81991349116622c8434925b114c22088e68bfb030c2fe45e194d60b942f0492b8e4a1c8c07f4929875e19541f94927945627ea492c46d12360fe2289c5130a1226a2491c2dd07fe158208fcc07023e3012490c05514d5247e22084349233206449b4917819e239a488c2e508c20fe2486c2bd0dda14ca029c053121700d401849098d32085434a4907945a16041fc46a78d4a1a9c53d40478066011c01848db8a1213aa395c64f0e5523660cb829f0b85235617082c691a700e40184081813a0202468c285031a09ba446cdc51bae37944464387870e0afa0fbcc8903ee322a193cdd11bc237ca182c64f0d590bde18282f7064d233e04787b6919b000c28e48cb9b5e23266c18d9880b703ec07b872300b60afa463ce5d1316397a462c0fb00b603da461cc8903d6322a20acded082a37ba460ce3f1ca11e8e3d182c0917f32c465c48bd85ca15f41fc412f825e0afa127c71b049e1ab245bc129056d22d618a830f057522ce1008203057522c6142817f04dd22363be87a70efe38143c08495111922ae3c788aa9053299c3c88828915f301c60288ad825a04ce09982be91571e5453d48a99baa22666f28df48103020437a48979a820b446a1489380aa1f22448c67f134922363c28e371106222672188879caa399a442ce870a263a22441c6650cbe16cc33384790b9a12722fec2850bf921f63c982c090f70a8453c48679972333a13cc93704f224fa2f8c5f10719217e4da883a90bb29bc10288558ada1562429c6510b7d210613e829b0a3d20fe32a8a330d5920f60ad86fa90771fac40247fd8ffa299a41cc0c9019a0aea41bc4f5106b01041a64833819203343dd48318afa160437448298dd61c7a413c9af13511aee35d87b7037104d609b813514f1208e0c482ba9027119406284348dff1c0c37f82bc902317dc1c6480f806a180a406c14b02b211fa405c14b101305f423f4227844e090434c48078dfe177a2deca670dd616f2402c93f127a207436f82c0855324f415489369007206438948018f961ffe38287c28ffb192c3c987fb8ba22c0438d41f383da07cc28e47eb92e625d416047e98c8e18aa3f3c4810fcb281c36e47db8a5a1f6a3f1c1e7007e06ea3f0caa107a51f762b687db8ade1b723ecc705136e26aa301c28f0c051f4616682c68f9300d4066818100611f0617182c68137029404d85568f7f125c0ed47bd83c6079c28e47bb8912121c15d47b9836a2ae40db47b783c6079c15f44bb897629b23d5c28f029606da18dca6f140a1b720cdc037033600c218cc31906360aea3d4c84f11c91e9e2ed8df48f4303fc54e80f88f3704b404780fa8f3336ac6e044759afe365221fc43f08e91e5e6708cf68f1b338467e447b88f6332a3c5ccb51995198e65a8cd08cc3319c6404331866231ea32ecc6718f51936249866319c5124e23d8661199911ee23d865d196d11ee23d864d194d11ee23d8493192111ee198847b18f90f061628013095e0f02198c473066231a22c2c2c50c921612309c9230c251b964eb86e48e6328e441b465b947e263a2eeca3f104d12a651f8910860b0c143984327860a2fdc19385dd181911ce182847309522fe2252c4a50cb51b2625286c88ccb199436447899cb239b23c3ce5b1cd51e1672c8e6a8f0738e472447819c72391a3bfce0909351df66f58dfa8ef737a46fd47799bd637e23bacde91bf11dce6e48dda8edb36846db47659b4636da3b1cda31b711d7e1f48d8a87c7340c1f147519a0a0f8a3a4ccd719d91d1e66c8cee8e8b32b46604735995e330a005c00b19391cce0058c9a8e632fdc23943058e620c145e84731979a2f921d5cec10755127675f83aa89233b0476244799d7e3b121a4c34919090ec61a48c8280170d240058c8686cf0ec463543498e6211e424e849106ce0d2461a4731876231ba397c3b118d90eae76183aa8b673ad42d9465b9d4a196a364cea30cb51ace75086c88ccf3a7c36444a59cf61292332ce790949128673b84a08cbf39d4250449f9ce2127a24dce170935125670a84948bab384c2ea865f1c3d17562ea8e2a87d3353c1f4448f9a9a123a23ecd4b08f911d66a3847487c734541f1445d9a261172224cd11089110fe686843e8cc73324330ccb30cbb328c326cc8d092731e423dc33118c911ce605832686631774198849308f630b4604847286630cc462c45dd97ea12a65e68be083432d940d0446f96c606821d5c4a9075611bc76743ab87563b5a254c4a90bba11bc76645dd87563b52252c4a51d1e197474244a58bba3a62250c4a11d1a197474144a18bba3a5a24fc49f1d161974740449f8bba3a5224dc49b0cbe388a24dc5d51c5d125624a865f1c4112562ea8e2c87d3125424d83e91ab9126e3318d6a892b19846bc448f891e12541f48d5a892b198c6b4448f8cc235da23ec47d091e0fa46ac448f8cc6359a23ec6611ae911d623a847d07d2))) (q (q (ReplayFast.packedGroup 6 0x8dc5508238966721ac59341f583de07d428e4b3190ee246c4724b2f99b6091466e4b2d87a62a841ea4b2b8ae616d254dc46d15352ca6426884f0b312c9e5028782912326dc44847478e8e33146694b25940e24da4f6c84f1349225e140820504ed1e0e53786dd161e1b8a24dcbf317960bda23ec49b0f051126224847c87630ec464b4349869232623c1c9ed0f05123e4f68e4487d3123c44b83e91b192c8e2478d8895e7123c6c34a5181b62bca28bc51714c917b652885ec95eb005457a48159056205258eca6f040e2872429c8610c6e214a52bc56f14ad29a62b78a6892fb25f453340538182014a378c6f114dd1d063a086370b7d20360be880c83370c340cd43c1801a0f0246ac31111a91e060bc8780872701441c94a9f890e2a7a183c30709060b8a52ec87910a5200e43f88028093032c024462f8e7618bc32485be860b0c1453346478e82191c31785be904b0b4452e88248cc319343304b198cfa1fcc28f4b1791fa23aa488c3971221242e39d890a92ff25fc5334b13909e213415e4b0d8906121415d4b0b8e861b72584ca6f0c2a1562583ca0514dd2c0e2408a6c91ab120c46a44959c0a125257ec19515f301540184af789f616d257ac7bb11a92bce06e82ba90c71b6c367482f90c620bc56a4af1840a2bbe1408234921b1e0415e490b8c6e2a8a233c46708691e060ba81710e722432397c72f0f010e4e060818112150e461c8839314f1016602c8a6495db01b4039823495d702343414ae9909e213456d49f19be617564f88e010ba92b9e03d8091046901de03b807d04692b8638287d315b61f0a56fc7f30f852b6e3a6874b05792b6644e88a1126d2b5e010801f115d0e4e6d283931b4d205640a871295ab206c38943919b4e0e446d24ad394f214140f4851a959f21342f545e9909217a22afca6f0ab22b742af4acd94ca065c53a4ac9837e2a4c0de4ac78c96299a560caa5057a21344724abd97960bdc5f980c2831718cc39d8aa2830f061c0c582ba95771b844db8936827704ec15f4ab7846201e411b4ab594ce331435f8ccf19c912fe5368509097a2b3c25f411f97be047a444c65f13da222232cc65914c92ac64268712955f010414780f4955b0e8c555c56d0ac52a9e22080cd101d2a9643a887905792a8e43c86530b7d2a7e1d382cd05fa23524cbca07132d06760ce800d061a00dc5454a9d99d633146674a9b94d60c0420d426b84e62aa41354a9594da2a463f586f8951f21dc48d86d0951b29ac1b98acb06e1262e435898a8f83120c3e04a8b8576185c01845f38be60e32544c86b150f23f44734a85850a06e20ffc35115920d3a0fec1fd03fe29e2541c0a10de92a0605f80c1057529fe2268a7894fb27b47214a7785ca15820c4c189149d29d628583c893871f3c4e186f294e702545304a71859e0afa534ca0514ad298e56483d0897f29b428484be89a313444bb8a6c94c3114c47c83d094bf28b44fd4a5b87ea2b2c1f9414d829a24e252cc3d5153a0f3a1c4c12507120afa52bc451012a0f4252ac7f30d59294e22988e694a329ac532804f0a160dc403085b6949f13d40db4a4d9282000c15f4a4b8c1e23aa524c93915fa24fa523c74f145627ea0dbc041036d182e180860a948b056425b4a43905e1c4a520ca0713f528fe53281db152a077251ec14b051e08c251dc90311cd20de22888369007210c40147a991ca1ea442685ae852f0a5c1184a3988a20f3248cc919057928de22988f9079928be51489fa81170f441ea808b059a0aea510c09307a1287651586e881f303dc03b80f891a316a406788d08fc30e5c0678461123d1a861cc82cd0fc21912311c6a10c45286e532851d02ae07740f981ef0671285e0db80b70371284634b8af70d35282648188e8940708c405c823493ff0b3c1aa42e387320b8c3e849f9827a0afa02cc05914d5047e17b8473023e2fca22fc81908bd27de1a58ad306a525961e58ad7079922361cd88838ada0f3220fc45308da107c47746c394ca055c0f181da88df11bc4b28e311b6a371c6d7888c86cf1b0c63b8a6518c6230c1b38c7f19251dfe23788828e5f25943bf449f88de127a2eac9650ba91936361872e887f225c21f447d912e11f20d0c6c30342193467e448f912e123a3afc8970ebd0ec636183b093eb1b0c1b343498d860d2223dc6c3034211ea249c6c30342124a198c1a10d860cc24f9c1a10d86193467b44738d86068423942f78d86068417b474580161d1239ac00b0e6919962378664894b11bc25246c988de1b22250c46f0941197e237865e8f0738c43c147819c621e0224ac9650929126e4b28e0b093527c67188e3493db38c471b49e78322065415d49e1935a26cc53d49dd88da246c53582e507dd276e4c882ef14f103f6142818d036d03ee07e8a8d01f521c6438887305791bc65158a050de1275e09382be93a700dc07b49cd99b6092466e49c5870200f41a949c194de1d3c51686e8906320c44dfc74f14cd26ee14082709373301c3548c04864f372c2ed8326933b05443708238932f1fac49e499186fa0dfc53c498f89560b6c1bb498b91f2239a2f7c6070bde0e324c3c04108a2180a4c1ca6b0d8236ca4c0c6c11b5d258e2d986670b9a258a4bfc719160e1ab2182c7f30e9a0c124bec7930c961c724bdc0cf0502169c138497992ee134c536496d88da) (ReplayFast.packedGroup 6 0x1f7e3ef86f29837081459c4c198e721cec15e4c17840a2c7658e8a66982b29b45158bcc95132c4c5444c13875a111440947ff8e9e1ffa59bc5d71825137e3a68b3689b719f413544d594d6136c26a84df09ba1a045324c138eea1cba5c3c2070e9e09b413f48cb9b2229ac6bd86c111952d463398556966f194c5a8468b853e1a2a250c4a10d91103e20a82bf1bda103c6f7486590ca2e1a4c0cd9114d636146cc89808e57399c7288b370d9118d631a872a978b207c5e2424999b6092466e4c119626246c4784c03829611fa42aca6f074621525e8c4ab06ba01d25e6ca6d18060af213dc27b053609ca137c29b04dd0d9601c803106ca0d425e5c4e70c7d199e33385cc96c7218448d8b1688df2d8c5e8846e8eff2f443bf479996c61e620d0cbcb179a06823b9cb630ee5175e5b185d688f72f2c5e6847a89272f2c5e6849286632f2c19849f397962f344f942f797960bda2f3cbcd0bcd1d165e6874480172f340058cad198516ce5e885b28b9b2f442e64c0f96c63712606cbcd1955302e5e68ca885132d8c6e341bd851207940de4c098bd626aa4d0c9a10f85300e37686fa90fb1e4443e4c0191fa239a4b1c03901ad1b265e886c912c52ffe0a78ac901a208da5fec56f012a25925fbca6f0b8e08242734bed808203d25eac3b914952e2e0a889389437339c658878a906b02545c5416392ee0544588414584c2058c0638a6b028a185c2a482e28fb726dc38289a4863713f40dc41458296051453241638196031c130825304ca1eec5ea8a6f17da032c06387bb14de045c084816311021d6436e831b0ade025422883cc82c7042408a80010196031c3dd8bd514d6096c13482650bd620d40208847022a04245378001109e16bc5fc8451138a0d3427e8b6f000216bc084811717ee2f6404a83cd02c61f6c50d8be4906b2f8c4d284fd08a220d25f6c61705d202945fe8095171606dc5f689a4836f13f44db81b697fb29bc427884d0afe16bc36e809517152fee5c484b897f329bc435831a97ef16045af809512c92fd636d8b2497e32f345e583311186179a3c6c78d08912fbe27e89a4961729bc5038b0a97db1ed4386857f0db92fae568834a97d311b448d83f097cf0afc25582c906a52f961cf886b07a52f8e4da89a497c31fcc400c73710012f76016805d0bc52f6e042805f02752f6623484c497af034411c4bd5890a120c30b4bd381a602ec0df49bf8afa26fc5374bd194ce2f445368eaf146a3ac25e8ceaf0b023ac239acbcd19561cd20faccd5153907ce0f981f5067109261248245057d2f3e0c28a64979b327c6508206979300fc1c081fe8ebb29f472a4045808a0d32372c6e50eb92f1e28e83ce978b25cc49f4823831e208a3cbc797087d2f0e4b98a48978314741cd83d688e7023c22880fa823f2f2c239811e977f23e45dec33d11cd2eee5798d9c977312544444bb7908a212c15e4bb5936a24fa4dcc4ab047e2642239c9b908e51c4e38982bc9177195445d4bb394a211845ca4bb194da1eec1728a44975f1eec0a24bad8e161b3a58ac5c5162a1be25d5c151126d2e6e02f8b9a8e4f100c04f8726871f36941c78da6975311246728cfa974f0e6415d4ba581a20afa5b2c3cd00f60f52224cb65089110fe5b2843e88bb2d9422e475196ca1d421f1cb6507c52e8e15f851d059e0f4a5d0c56f0dc50b5616a82c6973f02c405781bc81af035c0288030919f0f541e882cf119d2e762b2856916a502d653682e50d2602d425b4b8d85a224fc2b78b8c8b6b15a42da4b9b80761e825ccc46d124a01d409d4a5f90ee297a033c06700d60fba03ac3f900ea0fba5cbc57d0b021bba5cac43d072e10d25c9cd9f13051516537886b0a892e4653788770dd103f602080fc971f1f343e140a184160ed4050807e8d7b1af46ee48bf99d22a7435f88be8b5715f42d58a66971b08142b14b8b8ade281c1184b8989a225e415f4a4d92f229321c3c56b0b690cde6d28da7066e0e1a5c3ca05145d2e163e387d514f52e0e229834c949b13445264aeb80ee2baa4a6ca6d129a141c5c0c0b509812dfe24d865c929b25345364b7d94d612ac0b04b7b815e17fa598c84f16612de642388f911cd2a5e5358377152e0dca5bbca6b0a1e015c1b64b7588ae29fa5b6cb6d0d9d2dce37686ce9317211c4c54b718bd6299413f8270924f1cf449340eb81d603a41a94b6f8a2e13544d34b6d82b61bb45328a6d0a1e12da5b5c50f14d52da61cf86e896cf2ccc537479594ce288c3ca871c96cb34241498d0686930d2463b8c7e96c736f41cf8dba8a2f145c5354b618ade28141e846af8d5e1ad41604b5f8ade14943774b5d850203e25adc6551211111e21a8447087629e209ec13d02720f4a5acc8f908a6298409383cc89670aec41c84b285af0b5c1634b57811e03d404283d280a7063c0294b5588a2010434f43c195020f02588c939162224f25a9c1e903ca29e25a8c6350b7d2d3e4d48b0513452a1e6318661192632544618c750cb928c619e8a86801328c40044b4d94561cf450389fa969709fc459826c902f205c19e8712969315fc4724b478fe61a625a2c67d0e351ffe3f987fe968717ac3f987c296830a0430b826c967f08dc55b80d109551a963f886a50d390f161e283c8967b02541184b3b8bde1faa304c60906e12ce614080cf04d92cde73184a0966b)) (q (ReplayFast.packedGroup 6 0x5fc3c885a718351e4647c891b11d51bc65328a6d0f22219453380cf14de05fc3108b870de121963c88a6502fe169c60d482f8a2e268c639885106991e46536808314ce1e444328c37105e2cc42cc479584220af23c8ca6f14ca020c48d817f14d61e54102828511ca21442b68bff0f211e5653386370caa246c5368a330a2e23ac4728b130dda1ce458a897f0f2a25bc3fc87f10771320e13f820504e532063ba8de50e5e37d463ec49518f7392c5368e3b0c02221a3bfc7850efd198e2f3866298f323e442388ee982323f46084c7389fa2dba638c2fd18651bf6416881f0df922a614488a909290d9e1b38c0a950f2a1c6054c6f936a1c2c5db89a89843169c6104357888a0d5a601cc0307f130be1728c2e8ac315841fc892908da1a52636c4870912061c6154c6b81220fc2359c84712d11736252849f0b661acc24885cd075531a6020845709f60d6a633c151127931960a881b498c30a7c13b47418c9e1d02414c7fd10520b02541c0891505317e00286ae98bb06fc0a8893698b709ac28f80cb0ce5110e4d488e709fa110a62cc48f1ca9308623082ff1841315e37586ae988305fc020828518be09aa060c739018130ee2ba854c8937126c2fe46cd98c6299463b88c30d9930ae30b867898533664405441391f2211c473440b9bda37bc205841314f1308e01d81be8e4b1c945e04c1399fe11722c7ce5d1712397a221c45306b5020e0418a650a1e29aa1c3c58f08860e1a5b5cb6b14c9303e2f589a6980701d4593c06102752c766498c0a86b70d6c1a649ff86f627fa529c8b31805262e5938a6e916f152445b48cb8ace158a2ecc56d0bb118de31b873a916f139c57a82ba901736bc607473580822a121c2c38505dd020e0418b6714cd192653786cb163a2f3c59c898a86b70d6c1a5462b8c9218aa204c4090fd51b3632e85e686cb025436641d18412082c15d40838106145c4238968834701cc0488a5a8107145c1b28bcf10160d945e78083008229ac1478517134e13f460e835106c2299428a81d1157205f40c081b509ce053c0d184ab0aea26e445b899086cb020c536804114d61cd428b8a650a2a14141b2885106b60c0c4d484fd0f5606ec60e834b09ce15240f2844d0416299c53c8c2318610d965368735010629945358a990a2a0104147851711960d9427e84fb1352269c426884f159e30a41d68445182611844708a9318820d741be81c714ce06fc56d87f30c9e05443f4890914a530a639a851714d6020c532851511960d9427e89a713522b3c162828f1532010462e8c290356316a614c1bf029e052c27382bb18660b7c1ba8335095630ac046823f0252040415b825a94a71fac1ca48cb94d6299454c8048901721444d140838082145c0418bcf1346269c42884fd08a20d321b2c0410f5606ec1a6835109ce115c226835d06f60d840e3c7b718522d4a041c73514ca0104535828f040a169c2c88269038e13f430d87ab06ca139c041885106b6294c1a5408386ca059c1a8835d06c2020c25541c78b4e16441028a6b0a0a2a640b38041051e145c4d389a9159e21441628c5d1882012461d814b188a071c0f287b71016232c0468527048e08ea1b2c30306c930ee6208a6b0576139c61982df0a620dd403a87b7095629fe0a781be8e6b1cd453f8c3b02fe299261dc2050cf2211c47c891694ff29fc0bf8a649707139c6184a7f808229ac39a82050a2e19e40638c590e6a081433c80cb04d605ac0208a6b14da145c532850504f6072c5338a85188a13f427d814b1352232c2738c371861232e4c88a7e8e6b169c39a884711f2239a39ac0410b4e145c5358c5714ca29b402085a70a2e299c39a8e9d186e26a447384fd17051cd66bd8cf318c627d41a48735181a17f424d8a87181632fc3a383e30ebe364453586c10eda299c6628cd3117e33fc22e8af31b3a36cc14487731186169c6fe8e6f1876303c465844919f630f42f38c770cb9317e0e581b898bb11b41b088eb08a62a4a62dca6b051e2b240f1856d0f2131664288549135213f43d54c5790a20d6c4d488e709fa114c1a54a7f94fe2a4a39dc73b12bd07f66f68def081e104c20581fc9567271415f42fb86f60bea3c8c09508a227145e046f78e9a18d236fc6eb12ea1b7c3c886f6846708cc559823498ab052c6224c538bce32ea628c5e70f1530ee7258a6d1c76180461d4c4f8d661732310c5a714de28ac3104c4d9b0a3662625c3af0d3931266d78c0f1ba126064c08c0e988f20845da4c4584fe05fc5644c4389f629e2620ca6b05b20dec1ba4c3f829e12aa61eccbb1437331455a8ccf143530ee6ee8dd7037930e66f089f0986f28ac5948a0513f530d667d844897a30afc25582fa93f30fe403a89f88347068c0a78bd106a106f66f2877d0f4e1cbc24a878514fa3954733865f0d91020e03a85310aea30cc4c881bd02960aec041809d0de930ce16f82c6986315d42b3855c985f01d4255438785220e1a616c8cb181d30ae25580750a4615d457b899095270d545498352985315d403a48878f0a29f43bfc8870efd1a2e13f82050d151f061d987c0984f29942858a6a81831bb4431405180a203040cd412f825204ba612ca1910bd2f2e5e582ba924f282c4934c23940a291a610c3ad088a033c21a4c1f806e00c260ec29508ae0e1a3ccc8f9108e23c223ac4750f31) (ReplayFast.packedGroup 6 0xeec2ac41058e0a01544c2850b102e08145338bf714ce26142d289630abe15bc027850b1812247448a87f305a2065c4db84eb149224dc197896f12e205443078967170a04143e188b10e9a11fc589815315aa0afc56d82eb16752fde4b18c0a902f29b42be881717ee169260dca6d00aa013c2be82e5102e02d430784e71665302e02c80570fe61a543278b1305f1302609081250c1d1f563ea87c70b9626dc58989ab149227245068b848d0313d43404bd589e230725c9c6d9126d19c63f98670930b26142408a6d10d6329453348b1832e22c244bc5a50186225a580ca6d0afa205a54bc121024a2a5a54ec9150d0926162d28c2105a228144db893f130a299a53fc04f07022a324c2ca0510d61c14180850b0e9e1fcc65289fb0f8629b40cb8a1f144e1f1c172869309d626141978bd49317118421a4897832e0a7c44b48a9936a3022432c6cd18791e96672845c8d971edc53f45c589fa26a226ac56718750d863878b010b89071e5338a3310c9020e0418861186d059e6ce88a8810713540e3851702ce020c1b084fd10da2b3c4d3436189aa071c27e851713510d762f580c105790b4e3d282f2838f13545328a6b0a1e29b428a82d3186e21bc28b816714ce2184434886d0bd61b2c4d18c6910a2213c58980410d1e2b6c5b9828506c20df41ae837b038d252e3548100838f071c63247fb8ff6299a458c617112d0b4e537886b1316299a0b5ca6f0e9e28ac377416794ca059c2878a6a82cf2994169816b1162059c2d28c0b0b2221bc4308c7313461b2c4288a6b02fe1cd4347836106fa0d741bd81c691630b4c1028a6502d613544d384fd18811d966d9828885a729bc43582d289bb1e5c35f8c1a88df13f449b42d3984e0b4a1c3cc1b08f6337a0b5c16b09ba39bc6798a651186318c4fa8349001630dc430886b1bba29bc74e8c770b4e126c63f8dfd0d9a2c7465d8c3d197e335454e8c3508ba1d1c59183e91c7629ac6c8850f0d8236745368e4b0eca36cc300828912d606f46bd8cc282d730dc436886910d629bc1028b7110de2c54532817f19060a6c0b58cd108de238c1c38431084625a4549899114d511be61b886b14de11bc2be8c9c88df37f461b886b10c2299471d8cf31186318c4588661163a299c66289f5069232fc66988bf18261b3461e8c3516463a746ee8cd11cde002c3a383e914da392c3008a6b0d821d942378d831af6211c4b4446f9726367c144894b08dd337e35f879699b3223c4458baa99af078c5644cd194ca142c53548b185ee22c414f8bf2999b208442b4ccb851e293a664c00510f9018e03180f69987360c614ca6b1b221b046144cc191662d02248c64b0ba10eae24883aa996f1f343e144598ce6318221dc43b08b132d63278694996703941774caf88ba0fa21abc04106ad31860618c60995b0e6c42e4467818a119a655cb231b3932a601d81ba915336cc4544ca7923a002257dcafb0ba132965028a46994709fc1184c7d8e5e31f2650cb791901327e2b78a050abd3276102815c986f309c61b4c9b8ce60a1413b4c99940a291a24ec56f140a156223cc479093922c655e88b0992f0284028861482bb0e6c0ae4bf78afa2fdc27f4c95956a30d2646cc070d5e301242ac85515c63232649cae30ab13186142817f18c1324617b865c991f36cc5bc4c8d8746057222bc56b08ae2bda643c041088a03da642c56d012a08d236ac74b0daa1b9c5d64c5f8e6e2e3a61bc2d314ca143c535468b82fe1a2a605c4dd181506f65cc81bc84570a3c1158a4e9863379c6fa45cd9cc6173260dccb1198a10fa606c91b11d526e64dc823d1321302e53582d30a1e29925d9ce5d149a397a5d8ca2d13f52ebe54f84cd0575233e22888ce902f004c0078bb08fff08340098bae8783004c00a83c08ee7210c0bc88168ea31f4c3ff419d8022003c0ce43e98ea20fa21f1c3e307d11d7e3a8875e8b670f8c3af44918b66124223cc5b308f10a26144877297330a246eb4b79851237521d8c3b118190d261a48c0c88bb340422e4a35992a302a2c0c58114da28d4533436588820d925b7c2ff17652cce48d8b98926324c453746198526186258acc3114dd17662ec8a6e95eb004457a4a55966629ba3adc2070eb518de4368636870f13ec1c340bf962a29b2050c0bf014127ce27e8b6e92c71d2c3768806886f0b9c21b442b80b210aa219c151086510e61738438926315b4257855a90cb1bb41ad482f8416021c118469f980e301462f88ae8c4305445984297810e0a5a281c2410e350d6e533865514a90b4e1ad8517108e25a2163c2d3058d137e1858864888705f43d54181830205f415d443f93e610fa1adc04114d6110c222835b0c4213f417f8a93010629ac147851713520e0c2228041134e23845678a67109e21345368adb09be194c31586390d3e1fcc48487eb0a061bac58a444394ce29ac020828f0a2e020c310844309be21344278adb14da1fcc32a891b11d6114c1ad882f09fa17ac3158aa30c72227c44d869f127e1bf648487ea89bf137c37e44438a2e110a37ecacf0df921960c089628dfb269c427884d14da137c56d8b1316e61bb44988b148de31cdc3e1464999ca1e32281c5030fd61bf4160444982a208c20d0c1a1089118863788a6d0a2e299c4328b790c4219225bccb790de12cc64da8821126d21960418a650de2)))) (q (q (ReplayFast.packedGroup 6 0x55c51f4c338e161c342bf407980f22f2a07dc08f01f526e63de88ce87830f0436b89b8950715fc5a6439395020e4c54182ba945f281c5174c2785e229ea517c877145d307653387f312fd2e4e1678bc090b32b441b745f797262c4a1eec5f710b20f7260dc48b0c7d04ae047844b025603d21fac45101f10f5e0498ae707ad01ee03d806d07e9302e042807107e92ef65898bbc8bf70a142fd4c0185761524563c9e715f1298642388e9011e2982531ca6502fe2b1a1e7ca63079d2f2e0488a63179512763268a6518ee31fc24e4bf79972299c66a88be9413211c5044bed850a2fb25eac01f0032027c28e83f49797024403c83ce978b204415e4bc388c22e4617280749677010407c86ba9453027415d46c99cce197c3644a1d936e2692353c6a7168d22c60f3803b18b92196432845c887f331c21f485b871614820fbca6f0afe1b720f8cc89191629940fb81f0900f29bc3a78a1c8fd31d3c37447c194de28a45c846f18a3a296235bc67f1355168610389ba8b2f165c2d08a788d0729bc2d2885c8bcf02541478b548343047c3268c7f163a19742f38c3d196233140d04609976e2b5415e45f79156216c1ee40df8602037a2e7c08701fd0cc65f9833082470dc4091836c8b8f19f434145358fe61bc228cc055057510863f9874f16b9037e06f8b6714cd06761bd86b6832721ac65241058bae1dd206fca670b4a081428580df033a1204245848d14da258c08288dd194a22c414d82a10842015430a82c5162504160ce848b091a10d42408a6d192e142c10287f30b1a041429a819d091612342408a6d12c6325c28580df08da08143f9858d020a21bc435886d10d22c6c19e8b150dfe0b0c30a8617116226dc1a0829b054217dc1d789910326183c3048a7907c21a7422685188a6b329447388f911fa114c0c9861711620a6c150842100b2015430a84e70a6a0d0458a81351895146609b82ee833b081406f8b3b033a32942b6855e833b0814435856d0abd037e44b80df0b49064e276837f0d1d037e06f848109161234536843512c60be42e787c111d5037e082819d10de21ac2e3857d14da258c19e87e910d621bc2e3857d14da258c19e857b0b02081458a81051866327c28589b70e0a1fcc2c6846111c610d42f781930a320bac3258223044e11fc30487190bda26440ad80de8fd3213c17c419d98420be4475819d0f83213442787e8833b142c5368b010afa1f044a8815b109a213c56d880711622c4c0e982c5033a2f2a21ac461075a10d22c6c58d17a918ee1bd83810c752b1e5a981dc9373014c15d487b853621ea2fbcac70bee0e0c66647e98fe6258c15e8adb0c9e257c44d87e88c7718ec4dc46b785b20dda30fcc070d6e301228cc7eb127a2f1428c43559322187c1aa40df81be076a082c10514cd2e0e58987d8820b041452a4b5d8fa61f0a0f8c1f1057d26860278370930b26dc49b489f825604c415f41ef899e132453c41ed83de07b453c47d5817608ba389c2bf0956013c1bc44359072111421a46ab92361b42341c15b079118ee1238243057d18e6104880c893b230c58e40b594da15f405a4341841601fa141c56f126d054e090812506e504160a98109091a041441c8313075a168c230891e84a317bc15e417b84a20a0c38c4153820a168c4c2820502a504164c282d10a16041433e817b10de21a443686ff14ce0d0423688dd093a1204572889f14da258c1808bd514fe0cf460482c30c2a082c04380a1162a0a0412d82a105361bd40408991075e0afc304869d05da280c31d856f0d062f0c357449d82f621a443686ff068223740828a67130a21bc2d285c70afa29b44b1833d0bde15ec2ba891d122a11b458d867d05a2142c1808bd5040a26dc3ea849d053e0a6c52486f313221aaa1a0c34102f6299c2408a6d12c6173e4368b1305f10d060bd8a6710de26142d285c70afa29b44b1833d109e0be219fc8fd01ed05ee0bd848114da299c4b1848d15ca04144c282d10a160cfc38282050502096c150829b0842015430a82c51626239c6008453068110865ea8301151a06745c1899086832b945ea848d0602142c02c80550c2a139c0438b15084226441c689670e250cfe0bd848114da299c4b181050cfa0b4447582f9109e21345898adb0c9e0a7c3f442218af629e20bdc5a5060204142858a67044211b448a891d18122cec2858301136e1c144b18a7f17aa19f44c282d1040a157c64f8a49126e159c4b7897712e205445c287c3032e0a0412d82a105361d34275899116260cfc1a085cf18022d740e481d301ee05ec15f4221820a169453383010cfa0b4428588eb05f2114c10289b7109e213464f893715b61b644d082bd032e096c327863909d60d041e3417b844205ea082c10515ca042424688b0958f204402c8a8c820b0c040828a67158e0be4436886f130a16942e3857d14da258c5894ac78fe621b443486ff16360b44285846d11ba245448e8b3b12c60cf42f785a5032e081444b84eb136e327c3ea8a49065e1bcc355c5cb0fd618243558ac70d392cee236850b14da306c20d489f94321b844db89368fd31fa42df8909113e1fac524440992de25c42044105820a2b94084848d1161205e2bd8bd888ff016402b8694820b0c0408243c785261f4c07b4105820a1694285819709d60cbc546416798f62bcc0b34153878e) (q (ReplayFast.packedGroup 6 0x35d2156c8e9163e239a0e3c6e10e5102fe05f87f314cd02fe06380cb1afa1eec53680c31236071c43c86470ca21bf41ea80cf0196031c3e0825b04ca030c6be87bb017e1f0c535891b04a61aac47588e508a62144020834b0ed61da449c893d05a20ab21a5ca5d16260ba443186db0c2e056c53281170212077c1a6834b09fa1edc1ca8b56838f0f5406780cb018e1f046be87bb14da096c13280c3017e071c224c847136a26920e3c0c704ca094c2288041038e13f422481b6838f26940e38b12889302946b6861702120d32156c4fd069902fe536891b0f661c2c3868aa51582299435588eb11ca05dc429864714ba19445358453132a266c04c89090d321a545f687eb055a10ac09680bf0c1a056c25485dd03be11243db8a15000a209449f47c18c2a29bc3e088771a91290e38580c087ab0f5448d8d5d14ce273c38588158e1a2b021eac0d907aa036c06e87bb1af90f5640a8a6d07aa273c53348159a6e299a1eac7c11aba10b42118d7704ca094c385870d0e0a2b3c2f58c11154a20540008a431952188c52882d105da0294549856d07aa2b226bfc0590d2d340602c8d009afb347c5374d7994f6283c41d43c58a2e0f126bbc8510862246c472887910ea17ac4e78a669aeb30a46e84d73918606826b8ca6b05fe33fa6b7c58116bd2d763828b5c9adb045401482ba9ad714741e74c75937a31d26b4c57f1475359e4238a3a879702441e54d65825a358e04780f49ac302dc05781de9abf29940f38cf49abb18cc52e4d5b85be330a6acc08d095603aa3f7c7ef0f85355e3408a649aab0b4449f4d53909e0e326a8c5171519043e047810e9a9f0afc3db803b150935364238be2937326e40dc4d4b85a21fac49c4d498fce29b26a3c88110fe1bfa6a2c4f503c606ea6a1c2cf06a5350617b8bf300a11cae72a872a8bd317a447444f388aa13ca186ca650f7a077a0c7c18f061a234a60ec27f0f71136e60e84db12fd31d64238d3e81cf039c07283cc89370d241d8864d093631d254cc0cb006e2b1a0efca6503ba2a640ef4d3f8e0a269269dcd3b1a7b21344d44d3b8cfe269a69cc4131b2235ec5dd4d378caa246c3f9869892f708144bd4adf8e9e2b7a69ac6730ac534ce43f88810afe19fc4f64d318b3a205a1b0c36114d911ce08d84729a5f05fc39a4d2d85ba0ffc1f94d2b82ae0afa665c183199534a62c08a2d0aad349e0a8893a82cf11740b34d25916602ac15d4bc794062f1a691c095197134861cd86dc9a3f281c5904d1d92a612ba556c4811559276e4ed83d096ef29ac23582e516ed346e72589491c99263e4c782be9a3324ec0a888349a2f12b41e44cf7850222cc13a4ca7872e247a64ec095046220d42b686e2992729bc649855c81e72f7c0794c8982b61ab255fc0e901de0f32487c3f714ce0ebc3f9858281f7047407d82be898b118c26242218aea0882023c0470575106e67b841a835b06bc0d68c8c808b0c0402243b1876232241a489f518c62afc645444988a2243a213c043084d0d561808354877f0efc2244ad5959e2b525e2c5e9178910d617f8434982321846084b438e9e2d0a563c011158d32664358c98976321dc5d84c838f96320a0cec19d14d5135626a8a6e8d030c0434045c589ea171253fca7f14d5115e14a84568fef1fdc653485590aa29ba62fcc9d14dd05760ae8a6e939f1fcc62f45d38a2e273a2abca6f0ba6155a590ca6f0dde2c8436e4ca5876a083c0638080983722046524afb94ce2bec38f48938766306a18bc3151125014e18b80528fff003c3ff477382e61dca558c87f1561345604983ce9a27007400c81f09a23008c00f81f08f5701043d54d0f80821ee256ac70d0bd61c2c19e8ad49a1b1fcc5334d0b859e0ffc59648279392209a055c56f140e025451e402b822a00ac055404d86ee01341b6465794de28ac32b4d09804e0aea3f4c7e914dd341e5358c2f05ca0dda509ca0d142629ea682c0270c29340e28b89a69a030db41e4810b0152294267fc4ab104533f648482c0974b07740178ba4904729ac1ba8a9906ed112616883bd089224da16ac2c905a9182e27a804108a2182c1808a17106e0b3441144a19cc63a6c25044f389e62caa3cac095198e0f32395ce3b0e55093612687948d470b441e6469b8d461a6a395ce3f0e5533ee3a18a070ddd1cae5368e4b0c021caa67cc2cd079933de1898a6a99eb013c28d404b94ca0a7c0254cf18cfa016428d4a218ae21074510434b86f60d4c1a5885109fa2692017c1dd005e0f22677c5c715732ae40eb4ced8126043e20183d0821b0d6c086810f02b60f22675ca6b0a1e015c42c8b7696cb13d439a4b2788da118436843d596ca2c9c1ea49c194de21dc4e04ce5873e21ac5964ce3900e299a670c451007a2e8a66fc6e1140e24f20f0c2bb13ce01540f0441b94d6118420d4cd5895618ec049823299a3299c45587370ff533361cc82cd07a5331e2b7856d0ddd330e535846d0c1e2a641ba4b81970212da59ec2810ada081459e4cb9840a15b45014ca99032290a652c75512bd328e537873d1456143264bca6d05ca253216bc2c905ad320e1498095046129063a18a4093b7231428e45558aaa276a5e5c093179608ca639c86b162d31a6229851d079e0f540498a7098cb05446514c4b87fe0b644924c4199520afa61dc28f167928fe53287b7057e) (ReplayFast.packedGroup 6 0x188c63988d71b962cfc2ed8e6f05f61b341868cbb03ea1d7c3b685d70eea1cbc0b3852d0aa20f3c52d806d043a1eda1afcbdf0196031c5f88e3b1bba176c3608d7b18ee0ec40058cbf0e8e32ec0fa875f0eda372c2eb87750e5e077c53281e30082102473784d70c2a2b340ff8b6906c60d7c601440994ca077c0f181e7081e31dc1d88cbf197607d43608dcb061a059c2968551119d0bee4db85ba81270bec035828b00c214f453282650c7a10b421184090fb2342c3e085c50fc6147415f8a6701262d840b5440991c6213442786f285f701ac1458061094e1bec29e825b0d2e220443f8a6b022e213c60a8a66843b0b6417d41178d2e21fc44085eb02b629944d589a3125e2cfc56686ef00ae0872030c517022e14f4067869710fe22042f5826504b62994204851b03aa18f453587570c7a12ac04980610a3a0e7c1e7856f02d6299a3abca8d10a2138c4748a510fb62e2a34bc7a90dd110265358059009e015c3ab411794d6145c132825b1abe045a17ac51d057e01ec1e7422394d6099412d80db01b2118445a8d011421045e067876905ea02a430b8109022e096c1328a6b1396145c111805903aa147452c856f0a5a05ac53342238152185c08b82230fe6299a111c0cf0186087405f82530d2a088c34b83af0812296c500851d0dde348c53387770e161c342bf8a67169a29b40a247778f9e14d23b4ca0510d61dda17aca6b1396145c53280bf04d2099412d84a90ed207741e483c5019e1d5c5ec88d7136611fc11183af0812299c17a8a01148e0e7c0f98a5a8eaf087429e863d12b108763d887b50f521d5c11186970afe1fac10e8d5292b314f467d809504c2094c5af8b69178e08c408480a50c2d0a2e14589591456299a4acc707028920f628e82fb859e0bea3bbc7a913f51dae532802f0ed629fa202ca05188d0bce2348a78851720f4145814506c2299a145c15b017e099412d89c913960f144ac84a914d6235c06789b30d2a0ebc53386ed0c9e1ddc58988e511d22d241cf870d14b62b7c20282f3051526ce3f98a6691af343434b483d80d61604253870f019e096c132815b078a12a44e589c9107a1bb4533483d8a7a299c0b58807142227f4440887f162617ac474828b15bd20c64288301134501ae0358a64901b26fc5cb46a78afa2aaa171c15112750ad6537857d0aad01ae53580cf182234a422980bf14d63044622826904ca1a04035839f11ae220443f8d0b0fb617ac3e089a5134626cc4d6864718d2147415f8aa105c6160415a8a6714b6287c1d78071013e1a9c55742e3998e1d3c533406b982229ac1348681019e114c622826504c2096c12987a911ca1f744288af700d626dc2dd8517101a313c503883105c6078c0a78cac85c720f4533406b88a6094c13487dd15ee098412d87c105c61f04229825304d21f7457b826104b6313c503806b0f82099412d883d14cd0b8e536850f00d629fc1718b0a9a5323ac474839f110221443e88b1305d2185a684c5170a1616ea66aca03012932b60ef80b3046d20c632c806a901b29b40a242e3873631a2035c50f10620b8c4068a7f17b231a466a806b1a12178241ec4531456201c1cd8d0b19da31a43db8a7f03be145c41e4c4f948e299a622c14514da064c5334c1184d229ca5f5c5ab175929ce6568a6e8477331c04a8a730a3a0c340a780b304751fbe3e287ee8fa30b7c3e84b8b873e1f043f18c690ade15b40b58a6682cf3a6c61e81668efb21b431a46f38b5e1ba205fc0bf14cd129602084fd0de5127e01f81e703710d2e6c88b231b3a1d8c4c185d716f237943be872f0f0a37d424a8a7d1caa399c32f84a508f2313c24f8e631ca238fc2ea8df306963782524cb8b149224fc27e87b884832fac53240bf817e0512086c7d31a8502fe6a48a6d04c209a405f8d29188a3044132825b0fe6195448d871b021a1c3c41680c3048104361ad815b0a2e12a408686709a9329b41308269017e34a46228c1112e6030c3f986550e36090632a87f30481350e38287c2835f06bc0d4885e99fb062c2f58cb6848334dc48d824119f9311605f826904c21d3c537856d0abd093e53387f30caa093a608c26104d202fc53386550fe634a4127874f14de0e6c42e4bef94ca05645f5c50f07911bce5f586f2974b15cc57b4b5785960b1a59fc05902b62b3257fcab7174a08da52eca7f18d1214e3e087b30956214a528c4d717dd28e653584ab0a1e26844c7485394e22a4a16dc4ab05b60dca412c0a907911f5e3f98ae08f83008c00f814f0f6e311230dc4fd136e186a3d9c1e718891dae0548d6c8c4308d411c856f0c411da628b802e817b2b9c049807901791ca62f584488c8f13f44db87e281d70dec6a140bf817e098412980cb019e031c32380eb014a2cf2075c0cb018e094c13080cf0c8e0aec08b810901d6218404a856d147103ae06580c70576042408b8d6d019e094c1308647017e099412d86ab181a15b407546fd9ac208e405980d103bd03ae53587291ab203ac6b08b3f0dfa17fa394ca6b08a6280c4e283d700822f9a37ec0b303bd1bce27e80410699194604a856d19f1191e48d8a6f10ee30343d4845317f22c842b78095106a029415d811719f117764d987d7120a2804379433794d6364419b876c85e727f417940bf817e1cdc53344a980b2145c1e443d5927e2bfc49d434b9b06))) (q (q (ReplayFast.packedGroup 6 0x2e82291c0890de913162c0853f16d112b643783ad11cd1296011801d1079128e16c8a6a887315845334273840e1d3c139443188a20532214ca6d0a1e2c02210c90505590ffe6698ce8877b01344fc437594de15f41cd855a853b0ab4475887916250a666b38b1f1411089e4da84a4804f009c1b64223809628fa0d8ca6b06ea0dbc28b8830829b28145fe406180c229aa053c7ed0f8501860538a670e9e16ec51583c3014e16ec5338a2b019e031c06581b105a22994030826904ca09841298223077a100c113895d128a0c140a689b50531053653382d1059a0aec1748b1316921c3456f814d0c1626dc6938c82829b27b40db80ab0299089e05385bb14ce28ac067825304d2018453281b10196031c11184030e9e089c16682bb05d20ffc14e88810bd62e0c589860b13450ffe69289fa87870e6c5b442999a322ed2111ca670fe628ac3b482d10e9e088c5338a2b05ce25744a286ad125235bc53483cf01d22922113c8470da217d414e88a884470b3453482bb13f61bbc174829d11022c4c2f589a30c2a1a020eec6ff084106c60538a670b76018413480cb019e031c0c981b114d611445fe8a670e9e28ac4fd829d110207745338a2b0e9e1bbc53286150d0107762f58b1317c626944748453094906c6174861714ce16ec053839903261d3c51584510f29068613082530c2e029441a40d9873615b41e7403f83ce00fc31340a798ee0ec400580a717be047c24e8cbf0e8e02fc0a28e4b01862fcc0678dfd018e032c74e8a6f0b76180453280611bba38ec1298a6b1b22036473782231af61b045338cc519a622fc3af876d03ba318c36688c3008230f422e8af31b3a36cc14481bd1852360c3e081a114861b5434f840883430f0c53387f30532213c5898adb0c9e2fcc63b8a650ff6242434a82270fd610ac3088731087206c4151869f14921d9c0d043c3873623a417c84530ca2342c2b682bb021e1edc62a41dd94ce01b40ee87da8447112404986d10e161c344ae8957053a0c1415e41dd92c625744ab830516250366537861514de0e6c34140a7814e29bc1348a73091a122c30b40b18c821a1a053ca6f0736036405880a70a2e29bc532806105ce10f40ee89b70e0a269a0eeca6b08c215b4676822281b328246bd8abd0b7637f40588dcb017e07746ee826901b1088e3e08d70816316ec532826904c2094c1e180ce814f088c0588abd141235ec6fe80bf014e372c0ee85bb1bba09a406c422384d229ca06ccc770762002c24e8cbf0e8e176c7378e9d1c76299c66287f319a622fc5358d910ebe1b043b685d70eea1cbc63d84951bea37945bc8db31b3a2bcc22e8c3d0d9a1f4c4db8d431a7e258c3a68b12816309a413080b101b229bc532806105ce02fc134826504b6148c2b484c508520fe41f781f3075e146c02c86950fe6299a058c55d0b02299c05f8a6b08c21fcc2dd8a6500c20b9c132826104b6094c218836d009a11fc1d7864f07ee0ffc28e82ed1ac2088c41585eb139e02c457f40a784a609841348a650b760f0c06740a3814e028a1e1ca6f069a282417c815d0ada214453585ab14ce290c4b1874b175a05446328ab70786214a111c0d90fe6099412d86230c4a088c02c882483bb29bc2dd8a6500c20b9c05f826904ca098412d857d056a0d7c24484a3095a016401381dd09ce299c3f987bd0ac116ee53681448b2721445bb453980b2214417284610a1e0db2030c06114da0512281c7cd168618cc60d44a98fb62ba45ae41679c7632ec0fa875f02ce1db459b44a790da1bda216ca670fe61cdc62f84238b0220a2204cc7714ca318c6b943c58e9e1bba1b1c56f012a0f321afc4a31a2d08760f98cf48357113c595406b94ca29ac235805706da20946b6406194ce096c132806b00c229bc10e80cf03560d7c3f989730a4614e457187070e1e29940ad86ed0a2e0f1425481dd0d2a193c58988e905f2114c0028ced0f6d0d7e134826102b90d3617c88fd109e0cf447541ab8356299c0308a6f06c6096c132821d069a0f1453284a90a2e0774067806b0fe61a54327835f0a4614e457187070dda2c4c17c87bd119d0d7e12d826514ca0d8c0308a6f043a0d3425483c50fe61a541d78517017e29ac0ee839b06bd0d363878144835701ac030821d06c61024537826504a62994211806d0186051437d8a670dda06ac3f9874d0c9e1a6448485030fd506ae58989a90b8a06dc697806b00c229bc21180930082031c06580a503560aec6b6810908a20d32211c48d0916185a204c26504b6145c1e289750792016453387f3142218943578451012a2fb21b1c21d00c229bc035826504b6094c0ad84ad0e0e1bec28b8a6b06c6148c063840903aa3414058440984b6099428b876b015229ac53789770c2e042408584510a3a2f040478bd086c701841348c5e8163056c6b080b114ce0c1456487db12c62c4a1afc7bd14b50a2e3f58360843b1604030826918bd045e31b8a431625024e423896880db26dc2c9406180c228ac5334061828a01b4035828b00c2096c37d80cb019e031c47285f510fe17ac4d18a6b0c2a045a036c0c3028a0a2c4b98975191a2fcc0678769109a213c2d78d91157a12740358093108e29945358dfd1af62144030897718ee02fc134826504b61bec0ad835f02b6077c63b83b10016127465f87470d8237f45328ddd1c76) (ReplayFast.packedGroup 6 0x9c4c544c5812a114414089d2894712042d28205079110b62d48b38882316a43f043ef9ab629aa158c9c9135e26aa0d4c51d057e128c1fc41a5835206940d382b112860abc526898c87db1e7c53343c987361a9a192c5170a12268a186cab907910bd66c88a6b0d821db2145ce550d9106d672587850e55067e0cf81b484cb1144328425b8c2e094e15d86d7006a2b1a124ca6b08c2104211dc8b300fd08de0bf854e837b0bdc04f8bf2832700745c9416797ee304a054c5810a6e1ba2032c28b14d901860c18a74804f299401382690d02009c1348a73028a29b41308061193e21ac6274061804e059c1348a73028a29b4532806108da098412980650fb626dc42888dd109a213c68485af14fe06740c9406594ce096c129826514ca028c013826914e6051453680a900c228ac13983c3198e0194001864703ce357c0de81df0a2e21340ad8c0f0b0a2a520c9c7dd19aa064c1cd8ce280cb14740c983cf05b20dec685806519860c8c2a48325029630720deca650c8e357c28b89a88327147468a82be82cf05145368a67148602a43e68167150605bc0b98b4282cf09a40138a72815302a401382690d022992054cbdf023e19341a4800b00c2033c6c88dfd004e051453680bf1bba0994130825304b609a4737849d197e1d1c53381bd004e09a411b858114ce29940a28a6d1cde2f7c08f80bf1bba0994130825304b609a41398193098a35bc0548d7b0d821144087816705f61f6c5f080950a2e214466a81a082cf11442ed8dcb0c9a0d24005849d197e1d1c5328d91019e37f436681671a1619443db8c550c2d08de5378add10b906f62ab82731456064c6e585db078602a46bd86c1046e114453282fb0fb62f8404a851710a2237437e81bd0bf108de36681670ada158a0deca7f0a39068653f8ba28153094c132826904b609cc5328261108e35344b5870d0e1615fc6af823b122d009e0138a6480d7372c6c88b230cba36742eb89831c7601aa051cd6119ad009e55e80a90d9a01841298261004e29bc134825b0146114414383ef18ee068436080cf1b2235ec0548c6313ea0d2455e8a87197e32ec0fa8269017e009c124845d15e636746d98ddd0bb637f411b8e6f028a3a7471d800b0e8e1d7c3b682890eea1cbc63d84951bea37945bc8dcb1c9629b430081bd185a030c5f988c314ce1afc52181170f1a0bd40d086c1019e36446bd80a918c627d41a48abd150e32fc65d81f504d202fc013824908ba2bcc6ce8db31bba176c6fe82371cde051474e8e3b00161d1c3af876d05121dd43978c7b092a37d46f28b791b962864536804104a6301c60281ad0d6a10b43f5830c85eb0bd45ef83ed139d0fbe0638c85167a18ec05286171ada356a1f6c70d14610c3640f8a4885eb331423d42499976286a11bc02714de122c24686168343009c53781a10916123430b41a18342037406741a18152009c132825b12d6357c537839b08a21f042b6809519da2e8a06ec41310da21a439440db82a20fb2054c0a910a20c043ed40a9804e29bc054848b091a185a054c06108da299c0a28a6d136e1c1436089631cde31d469f89a713da23744268b130a2e29fc0ce8abd0c9a0d24005849d197e1d1c5338adb18ee35ec0138a6f015237f40a28a6d1b223a743008e4b1c7602fc6ee826504c2094c12d8be10fae257c6588bdf013209245fb80c30dfa1d7c5f988af0eda2fc461e845d15e636746d98289037a30b43c68cc50f1502a603080db01ba238430a87da8147145440b4027804e299a035cdcb0bb63282013c14514da009c28b806100d605145368a2b04a60994134825b04e602fc0c983c3004e145c030846d0a7a14b4532850b05f6028c0ad81df061a079c0f183f905b20bd2051ca6514da11b437d86f905ce25dc252806707f201d43db830d159202a46b08d6d19fd01ae403888111ba21fc035850b14c901ae2f589a2804f009c063402f860229fa013c02f004e042c30b402f80d602a405f802705b20514132806104b629b42368a6503be00bc533816b032614f429681e305e901ae05280a9004e0b64132826104a6096c2b78a0715fd009e035825304ca09a412d8a6704e6009c29e858104c233ec6b78d5f061a147405980af046d01ae129826504d2096c5338273004e14f40a28a6d00d6018423680bf098a1604132825b121e056c017895880d705143698a6c804f099412d806b028a29b401380a314ce2b7c619880681470184236814514da02fc132825b0aa20fbc1fc83af14ce1fcc27f40278b061ebc0a2826504c2094c030825b017e068423683f900ea0fbc0138a6d0a5a185453380a308da214446e804d169a335428e40a38fb6294418680a9173e028a0d0c0bf00c211b42c183f9028a29b42da87ad028a29b408a81a10a1a28ac53345b5809a147453387ad04c2094c51586430dde15bc50180948b070514536839f0aa2201c53344ff8b06056c1864029802e0044537848709fd009e0148026822327e426041078222041c51b4287850e164427d85b48c73122431c46838c6e23f45de465d8ec636446ce463d922a3342165c2cb0c79046608f865c813f046c04f81188c830cf461b463d804600743784627903a25cc1ea462590320f52308c92b057d182e090812707f1171663f8b1c8b7732d415e45618672296217ac39b05e914fe04a8235190a)) (q (ReplayFast.packedGroup 6 0xa2e725828b14d908a64618c630736314c648827f0ada1f045f98451021e08a2145ce3b0c022a0c53e87851d3a0a2a4bac4b50e7e299c0c58629162621d448d88e48e7f1cfc3858cb692e7202c3b446a387aa15bc3514721908e1c824acca07176124be65588d8924f314c64a466398a6198a092c1251045189631285ea921f0e6c1cf8b0a920b38ec63e48f194d60b942358cea896b1fcc53344b1896212d418648ef99e6009a470ca6d0afa1eec26041218242049c1f844e5979e13944d148db90d627ea46cc6c1191d220e04a888291af1c2c4d2442590a211b421288e4919729ac1b7850f14c901be0f3804f00dd22fe2ba85650ab502c63e680b0917729bc0e8885487e30fc456e83f6915f15bc50383749153065c46d44759ba2374c23a8dcb11f235ea44bca6d09722b8c25e486f82b221a61ce8ba68fcb246c3f98b5a8fab03543ea47df938e285448087de8013272c00445578ade155a38dc7e514dd1c3e38d870f0e391f8e0c184f50fc521962be8b9090bb0a24429cd911b31210e25282ba86a326441a8483d920623a2415c46d08c223ba1bbca6b06fa116c1bb4825833a0afa40fc8ff088a239a2e7c2810b9d20765b98b12900f253c5fd422d8612076a08fc11f146a31dc08c4225844a08b407b430d861a29923ecc15106521ee23e9cc7719211f462b78a070ab91f3e28e83d08f630b4417141d594ca015c14f81d4846f1dac5f9828f046d1eb64618b1c8d13245447a88f08b931a242e486ee881b2d9405b8a4e880f1edc203840d16a51ea648d847e8f3f29bc2be85d88f1b3314628474590d631e217bc2f7146a31dc64841678e8a059a0cac64d0cc21d1c3ab81948ed336d45cc42899b6a0a223b1cdb317311976591865c8ea32c8c6cf46d595e6197222ecce708b91b366738c3487630ec465e468b876232fa005c3b100150d261a48cbc8cc30d2465f464d8692002a08fc11f0cc118ce08f864c85ef0bdc33046298e6e33f22d9c17f1a9d16b64c78a6a8147028c53245a38b462ab22c3c62914d9104618984108b0b21ac493406180c22992233c2ff08cd13ce67d8a6e86c728141b144e9942a270a14ac29509e512961818a98893b1d4c5b942978f960a5a24dc8730b09119633e83af02261a72143c44f050d0e8616c84a48567193c3a685be81fb03f40138a6a81fb03f44c341fb954a1aaa0dec84310ea32a207ec03714ca07ec07e8a6f0b4e318410240fd83fa35ec481884711ce0e7c504846d03f6299414f80c30f9a29ac53380570a6a2f840bf870b0e1a0cf414280a308a203f40de8229812a342c15941fb97e60bdc07ec64d0692299c66281fb17c2127436685b3187a32ba01bc03718ee0ec453280fd19e6065c5338cc503f60f8c60985b3093a0bdc5f980c3053e1b54274849a81fb03f45f08a6682d723d42d640fd8c6605ac63b83b106ce32fc3a8846514ca00dc0c186330e1a1c2c4cc84f501fa0544020836703fa35ec61e86cd088608ac114811f1a82161c5928bdf05a21e3422883a088cb1d5c65743a187420f3201bc03708ca261c0138a6a8beb211c2fa446598ee0ec401b8bdf023e127465f875119e60f8c3ab8c12806f00dc39e8a66806f00dc0fe8d4d1af505ae63b83b106ce32fc3a88a670eae1da443283e8806f00dc53281fd1af60614319870b0e1a1d8c3c68a670d16281c68f8cfb0dba05ac2c0839f14da11944918b6b17aa088a3c6c8471ad11d8e01b8c7707620d9c3a88bf305ee1b343b18cbb07d22ad422e463398ee0ec41b38cbf0ea233cc1f18757182500de63b83b10f1a1c14679879f03fa35ec3c687090e020c24382879514ca030c14f803714ce33dc000867f0c66306a3cfcbf305ee12743a88cbf07c61d5c6094795908e240c2bf88e68f1b07f46bd884703fa2f8c6bd478b94d60bfc12441678e8e059a0cacc1307c5059e0b383e281af26f442389a4806f00dc0ca830b01ad1dde3db81c08ed70bdc3264769823e273c5ef4763997e32ec0fa41fd83fa299a3abca67198a1afc1ff41fd83fa27d41a48a6518ee230c63f8b1d0ea21d7c66285b28d071c343414751801632fc3a345b3997e334c45f41fd8b66318c0fe864d0692002c24e8cbf0e8e1d7c5fb8a6717c232c22d9c1fd0c9a0d240058cf30b661d1c24e8cbe8bdb0e643e8449b94d60bdc5f98a6500ae11ac0de85ec83fb1d440fe82f70ea2318c382811f17be1f4c5f98a65112e299c3f987c30e961d3458989b71a7d07f624d81fc823b04740804751823e2f7c6318a6f18ee0ec40fe875114cd07f667985b303f73314533800b0e921d1c35f8cb1197907e60fe81f903f6102a395cb530371162613f85888e530a1464344938aea232a21fc493087d1ae660386b918091c8648182ac8e1f299433e815b19dd137604a856d0413082451e443f89ba10fa383c451140e0f341688aba8d8b26c436246fb812a28f237cc0d50bfd091611782450e3d0a4e14981510e42343a37bc3971a151bd664c8b0314a91bc61cd86f0864f377419346298afa18a2379cb5114dd1b5606188d8814f1cdc3e280a68da3299c39b87f30ff91b264618a648d4f2a4453646978ada1a1e2d284810ac5119e22284668c6b114467c45f98a1e09222dac2bb007230022c2c7550c69160e51988ba8aaf281c64944198f6e027604e83f2882f106420b8b5289ff) (ReplayFast.packedGroup 6 0x7ea10dc3a308cd084e06c804108a21b443f582850736155c52482d1110507ee1ea8aa5054e160a09aca6b0233120434041139252242206cca6b14da114406c8451022613f44db822700820b3c0968a66822729b40898119042227b208cc11914da044c48d850f00b215f4172839b034a21442c985e106da11a4533837f0a1e1144289817f1a6e157414286c30ad2159402084ab026a358a06cc57d05ca036427e89b7044e010416781fa81b329b40898059038e29b4287817f0d8629b41cd857d0a1e17e406c8851084a235c2bf860881b329b428785e114fe12ac28e808f01b107ee1cd817f050a285c24f81b90a3a0afc1fc88cf025611a45ce41c7842227b2096c45102fe0a140dc87b7011e2d5407a812d1a6d069647288d71549046602c8a6d05fe12c2089c4810d01018608c882100c229ac4da805911f231d442380930892235c108833d043610ac3068605084e044c1c18d5105fe104a08cc0610662085c4da8213038e0694224821118ee211c46b8c63191608546038e6f023229ac1d1844109fd04666fe81fb1bba01ae5ef8633023e198408c8c5303ea19343a38a6d14ce331435f8a83199e0c4c74e83e900d6192415a847a86630694536818f873626d40c7432794ce28cc32988ab0e1d086e41088f904350ad66308bf280c3018441088f9043601840d28a6d0da2309210dc21b042626d4089c84710ad01860898217042601844e381c680c3044c03082b51bfa069463181b50d0229aa189c8c317be18cc63f8b1d0f4a333c630833118a506d671d848d09162f7c319811f0cc21d5c10a8c0711860e6c2ed8ddd0c9a299c35f8cc50e92372c53686010c0e31dc08c8c53199e1e941f482f50bae1dd439781b51d3a281c5238a430afd06d64618bdf023e04646298ccf1c76176c6ee8d9114d6372c271839317e611ec3248cab11b237946fa849514fa06d42ea832713021e5c4778986822706941cd8a6d136a063a030c39b0626123424581a514da299c5198a6b0e6e0d6c03084050fca044c1e04405936a063a189c1a514da073c1cd856d0ab1063e53386d10e6e1fcc0c742b5874629ac189850b088201644c58a8d030603240668615067613aa0d2ca67056a0e6c2ab857d080a0164535850f05ca06941cd857d0d2d06964da884711ae1f6c4d489a5042206143618609150615fc5208a27034a054459383f910ca06a43de803b037e0a120d2c9b514d624f448c82af0bea174c23689d113b2219432d8613034a10aa304c57d02b9168e3e287ed0f1e1c5229cc2110f850ad639b8959056a2b8c0ae42b58e6e256415a41c78f961c140e345138e6e281c52f4405880a299a24cc9411009101620288550e6e2562202ca6710aa144c41084050e8615f41d687d111b6253c4da8bf510d6126451385390afa168a29ccbe31352084421b87410c1110de15782a50ba610dc39889d48a2712644da85130afa0eb402c856d0ac61a1c5f181850d8620cc22083ad050a276c04487bb062e29aa058c0b114d6043425a8a670e6e32dc108853906be10a42be8c7710020d9c3458757198a066402c850f0d861afc39f8e4d073638ec34686290d8e282423685f88d8f120473784870736176c6e5857d1bba29ac28786c3004e364463b800b06ce1a2c3a38dfd1af61b0411485b50ebe1db4667820f0bae1e943ba8bbb0e5e323c6f28df5092a29f42fc846d08b611a4472857f1d3a324c3bf8b9d0f7e3972314c4b5021a299c39b8cb7042214e4535835f0852066402c850f0d861cfc346839b05ca15f40138059153e16d400686f30afe23942368c2f119517e653582e5185e0dba29cc73f0c522a94426891b11c912c62fc8a6a893314e453544198afe239a1afc4b50e7e12c4086805914ce1cdc65b821103322a0c535857d0736026c1438027153e0b942da800d0de612641af85c107420a840f984188d1b2c4c53582c5004e2a7c2da409b81361ffa258c4b1130629aa258ca6703161cdc25a873f196e08442588ac10d1a34da258c18b0e6e043425a80590e7e32dc14f821109622b042368cea8d23250c4a3871e8c7b0cf43cc410d821a29bc3a187cd096a1f0c108870b14de15fc585442380b2056c0ed43dd96fe314a030c05902b60182086c10d0e6e299a0c7c83b0c4e108c3e8410d94ce063c3d68903096a060c5368cb7021a267c4cc84e90fee0f74535841087bb282431e869116ca25bc36387fb07ba1c423d6ca6b1306063c53684b51412240c4238827012613a44e5863d8d2218f221ecc7f0f590c360ad830c831f063c21e897514de0e8c2d38a6b09ff0bfc27f49838b4e10f41d182ff09fd25d625a87cd0e861f0c10889750e861cfc50381f692eb063c2d38a6b05fe009c2308b94831f1f3425a818f14de1d0c3e1821114de1cfc2bf8b0a831f02c40c743eb8afe281c52341cf8e8628ba0c7c1cf14d616940cb80270602142c25a805914ce20046ab8287031e122c24684af151a0df41bf83eb05360a8443d83390aca233c5b243eb8b4a326a0e7c4b50e7e073c5378743196e08442bf8b0a839f02c453586c11b2212d439f8e6f1bfa35ec6e585db12ea37745338cc50d7e1cdc4008cb718ee0d9c013821100161a2c3a487570ebe1db42eb87750452333c3d28bbb191e37946fa849508fa0a2a058c4b50e7e0d3447e868d0d2202c41f581cf1779))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c27a8255007e16a41348263032e055c0ac8b65008211440e2819b121e2a6c15d83a518e602040b5422988e229aa0b5c0891745044e00285a514de1d0c533816b14da1424134825d032e29ac17287f3045221445bb89b509e616044a8894d0976056c0ac81b504a629bc50384f30b021fcc58584991abe237428e811284a70e641ce82528453299c002816b0fe629b453582e50b4a29bc5038743032e2c2c4da8b97110221fc4a884bb0bd6140c0ad8863062606d40fb85f1093105ae00285a90b4a29bc585887f110213cc512821514de17ac1ae816a813f11ac02b809e842f1c3438581f6821b043415a416b8e86211c2f5816b05621722088c2bf05ba0442108c5a50545069e72e8e5f118e134c34f418f97be0e1a08fc977074100165338be1000903f630f8c07180a06b435c86b51af1037648a88f511d102a66ee83c080c711b423082f8800b018c0548a6f000a29b42be8c5e80d729b40ab8bd3112d018e533800514da02a453780630b3a09740548a6f07361fcc0bf857d14d60b942878d5f0cb2084428e83af07f2249423f845b0746146a031c06b14ce1cdc0028a6d015229bc5358429050a05fc2be82e50a1e18dc20280270b3a164412e8041023e015402784e71256018c4288b13159e0ddc32c8863057e056c06e889680c701040138a6d05ca143c17c846d13ba24942038a8500c6196451c40dd8996298a031c5490646018a035c0a914de169a002c0dd1b9602a45378a6b00d630846fe80fd0d8235ec002802714ce1afc6628c6313ea3a747378c7706ce364411486610eda07d42eb83dd1776323c149857d18bd03760548a6f14d630840138a67080a261a035c00514ce290c63188c314d602a45378e6f1bba211c4da89690892209c3138c770e1a01ac61080dc80d730846fe828d00d626d44b0895b12920c14312406b840a063c03581a7191900165358027130e10742138451015229bc1cd85db1b9603f453586c11af6169c6fe825d0b2216741428a67148638ec0bf80270fe61cdc35f8cc518c627d47378ddd196e31dc1b380a30e1a08a433081f5199e1e9436a85d70eea1cbc6c88bbb191e37946fa84950516143c172857d11e2357c108851d075e0fe449287fb121211fc22d887d0a36001410b442794d602a453785a714ce10140138986883b02a453785a714d6009c42389690892209c4c3828d939608544da884714ce1fcc39b8a09147624544558cd10c9e17ac146869107a90f764618c63040a1e9463083dd199d10163f989cf0e7e1a0a1e0c7a7078237921f5cddd0bb61dd21e0c8530ed10e8e5ce88ce87270a140db438390a22a32037c4ab00de0afa1bdc7f30b7502a63a180a914ce0dec3f98b8f0e7e1c3454140a986f629ac53380a90e86281c3f98b8f0a061cfc386800103ee10a42d38b6e815329ac53682e50a1e0dec53380a90e8605fc50385dd06f22e5c1c187f3171e140c39f84390e1a213443f83fd080210640fb88e5148223dc14389dd02060ebc02786a50a3a166c32c82f110f50e0e287892308d61c9c111437b94d6009c4c34379873e348218dc31b18b90d6e6c28c2881530ad40868743096a01645c787cd033229ac28786c3004e0b941bd84610a720bfc1bc84ab072e2e5403a835b01510dee3e68743096a14e4086805906b629ac28782e514ce040c281884d11c90d8602089b886bb1d0c3f7416b922a05aa1adc73f0afd0cc600c801b071d0c4e53382a314da0b94142805917c2009c1808041081a0fd45be42b594d6009c4c342a794de1d0c6be42a394de28ac27942939c7637742ed8c8083e31bc416781f0849f258c1f5421796a62e743db808f083a0f4210ac90109d1084e1d782118736147452d41b58f26124209ac4951d3a221a030c0610409045e16b82be81b32a7c421404980921eea030c06101b206d453382170c0e085450c85a3148618dc09a8117050a206c1088a6b184108460208bbd05f223cc47d891d0b9629220daca6701b2018402c8a6d14d623c421487e5023d04d631b835c825b0b44320411f94d6143c3c582e502060be431b8acf050a05fc535850f0f160b94013811f14d60b94287857d008221442f0804914fe1b0c1bd84e70c21047e17c846d12da2b440d8410394d611b442c896c81b329ac020845100c2286402c8a670c6e0a1406c86d114861fac5898a4905a2227440d888b044e0af447381c7082103665358a6d0a1e1e2c17280d9085229b4428802715fa2eba06cc2f908da25b456888ca80c3036408f80611cde299c0968a430c0e2a0c3048102825b299c2f387e480c3018427a81830082299c08f845117c204d45358c63050a1a0418089ff1676122c246812d107237f40da41fb85a2158208fc0d90426299c0fd86d117c205fc39b87f3050a093c7378a4308a229ac0818a07150608444f6853909fa089c1498d4a82072f7c5338be118c6047c46184511d3a0a8c6298095130e040c63b8c90854737742ed8dcb00c203f453586c11b221db42eb877517be18cc5338be118c6047c330875707361afc66284511af6333c3d28bbb191e37946fa84ff1bfa2412081c103155d093e3f5839b008213d45278a170372127c0a8851d03d6233c36f856f058224f449c82a313260d820fdc0d914ce28cc521873700821b445f0891b049e1fac1608005105a04b427e84f5038e) (q (ReplayFast.packedGroup 6 0x1cf42998b131416078655d881b1121026e04d83b5076629ac21488428137299c0eb8637040a29b42be86e1143226dc04d85a503de1ccc1ca8abb0cfe224412a82d10a222144174873914d629fc3678af502b60784421409b800a00a404d8617137507be1728a6a83c30c1444b41d7840a29b4002828d0912121c30b81d70a8e26ea0ebc00514da15f4102839b062229ac287828d136e1b8424484870c2e0c2c24b81d714da0a34002857d040a0e6c1888a6b05ca143c4db86e10912121c30b856f0aae16740f78a6d051a120424484870dc229ac2be820507360c4424b85570b3a143c4db81f3045a07cc20083fd0a1e0e6c263897910f607840448292845b1474027822d134a214453f41ef94b20b4449d84cf12f213240f789e701120f3a0f7c84103de24d422d810f17120e24027836e83af24f455d84cf12f21324168831307fa147443d804f1a6207cc0eb431394b2149c140827086170c2c55d82d107360c4a188c5910ad21572185c76114da29ac28782e5112e0c441cd867d0afa056c5338323062229b4535850f05ca225c14689b7000a070c102839b0aae16442ce8489090e185c185884102ae0ce428e84f910b50c8e49487670ba10c4e2288882862329b4002828d0912121c30b89b714d6143c172889706160a0428f430d83e633d428e421d8736296410e86f08617055c49989e7039a214465284ab0bc10b761508bd8851b0b741cd830b012a0a32185ca6d040a0f22182cca517110bf6061854e85bb08143cf8a6c856b21843c842299bba08a20f8c39b08a2043c6898d1103e10ac63b585fd17e50a9e737865e84a32c4c33f82508547299c3758369040e136a149c45102190a36294870685171fc43fc8a7a84d321e439d4263937a211c4d2422b9956360c1f58d990e5e202c3c280a904550956589889084a70b140448d3b1a360432127c2d1110508563978214826b1dd444c872f02690906618822b827a125423c8889026d085644c8214845322645dc8136843705ac23c41b59c7e06d210ac785092a06043ae83ab1cce197c0b541d5891e1e1a0deca7d0f0d06d653e8e56835b37943bd41a58c9a1d220c5c64d0e8d002e005874683033a6c332416b9d36199a09ece9d0cc904de74e8666826702642df411995a62992089c54902d504460888a6c821b0e5411440fd8b02201a007c00f14a5026e04d8a6e817b2bb403b80bc81f7251421b40bf8e7a2562058c1b514cd029e1cd88be81030bf42f64065801a1292029c92f14d5012e04082ba807f26d46038c05035a03f435a8a1510bd0016002804b054e169c01f8005054e014c5338a6b0096246c338821b054d00fe5338a6d14d6012c002873712b200fa030cb89112d014e1af806080a3022409e404b80a2001453389c10e6e29ac0328a6b00a2001402b8053021a29ac536850f000a01443908a67108e015c4e0817f017e0a7c02581d517de0ab422980a701f5019669b87e512361aac32a87f3050a19c443a88790f5205fc05885a5021a211c39085eb14da0ab405f825d064a114c3cd82410a361edc0ad8064821b211c4da8a670e6e08540498449037a145c4e489cb0e1a17ac19389130349029e22980950ada34745ac405394d6299c00289c100a2060c2858053108e1c841568453017e012c0ea824f01f6122c18883a716ad025e0ed851b02b619f44bf406599922bea028ca67000a01440328005022601440c280410e6e001404b8851159e2a8c3298a6b0132143c22880eb014e34dc48d87f3050a359423f80f50d8604ca04bc0510e1600143868aa5012d01960898a6d08a228cc385870d154a010439b810d159e266c551862f0132179c69b87e5050a019435380f5105a315a086c70b0e1a2a9404b40a796aa0a1204bc91b11c9014639b8051000a025c39b80a70fe632da053c737000a0a9c09b890b0bce246c33882f914d601640308b130a1e09741868862812f29b452180970f9a062c65b817f014e0a1458987f50455025e5368a4300821cdc002810d16262a8c1428097017d0436002810d00a2269450e8a6b09fa010400284510232089c16782cd0f6e0a140dc8b5501120602086c91b0ce20432115c421055a23dc33b89a5135a06dc4f088ab02a2283c3b8413782fe010400282a70bce34dc48d82850ce202fc14383f500b201843d0859d04ba04dc2f187b7173a105c1cd88ce823311cc05f4051800a0a9c535805114da04642d241cf97be10fa058c0b100c1014600281cf14de29ac1158051060220dc166824f8b4a1162115c005039e29bc48d8a670ce2044c2d2806084531a8c49e411392361fcc4e7818b0e7e205201fca6f153e299c53785a7000a246c45d817f017e137c18588d300b219c2002c005007e044c114822b0fe6299a115c7cb090229bc3a187c31a8e1f9a114c2850226001401f848114de1d0c0cb85450fce0e7c27a822b06c108462288ba28227299c1148211022629b20d0c451034108a65338a6d054600fc00282110aa214b40cb828514ce1bd427a83608423299c5f08a6f14d600140cb8285081a01045b2803f0916123430b8ae50a160c044218af9076a083c0408c9b09560724546416b8bda210a089c7cb0a6a1c0c127403f807e00143408a6a807f299c5f08a67000a169401f85810c8500fe5338005042208a408980050b4a29bc533821114da) (ReplayFast.packedGroup 6 0x1404d80c7019626d431386011c761eec72586151cde033c6fe8cf30562001c63185fd17e60bdc3308757182606542ed8dcb02fe230c6c882f50bae03946c880cf1bfa299c662839b0bb6372c17b810d18ee32346488c53192a014c3bc872f0f0a04f423c81370cbe399c3ae8495186237444c0838717be03cc076820504520f42072cddd026a014c64a8c5318ee324205cc0b9056d026e002817f0b11025e07280050b4e03a40778a8f1bba001c0bf85a501b21acc28b8a6b04b2357c6e582b118c617f45f982f70cc2230c63b8c9118a607d40c58cf318260fa417a85d7104e272c01f8d910c0238ec29b85291bfa39bc04b8e4b0736176c1428a67198a32540298899092a026c6f08dd113020e1c5ef80f3107a16e4078810f18961b2c0d440ef800a001c07280e9136a281c29481f081d3001407285a71bfa169473780971c9603642ed8dcb0562001c63185fd17e60bdc33088c319e6299c66281950eae00246098e3b0c0225a44e48c771b220bd401f8c910bae314c64a80530ef21cbc3c2813d075604dc32f8e670eba125444c8c311bba374448d81e113010396074839b01ca15b42b140e581ca29ac063820d022503a6002800714e605fc2a085250af609ec0eb40e5800a05fc2c4409781b20e6c003828502fe15f4535850f05ca084c06788af02c6185c04b85a50b3a164412c8969136a25246af8659061a0f54588892505a20544474826908a60f4c04780e501d20afc0df8b9d08b60e1204bc00501b215f4535850f05ca001c10988af019e03744da81af051a025c2be839b050a05fc0ab84c312ee2f4c5c684c701de03a455f83d30ad214bc13d8338812f00141428a670e7a0364515839b02fe17f405f809700060a2c6af40978a3a07540028a6701b228ac06e839b02fe1474492892907f2116c134852f173a09ac141809683ab24944948c5b0cfa24240ea428d8afa317a0b1c1590ffe058c261428b8cfa20a2141c67d08fd09a628e8a6105960afa109ca6b05ca143c002857d01b20e6c0bf85fd108217ec33e82a114ce09a42d28591115e024c4ad896112fe0ebc325892913ba217c10988cc84d30014535828504e20834116421382ae130c2638339125224220f0ca09031d0366002800703c205fc1428a6d01b2122424386171082149c2c8859d07360d8427c8339012a0f3a06cca6d14d610a410980c701b1084e0f082130a5229b4535857d08e200145628007050a05fc13a81c3115e34bc129c4fd03e1084e53681e1158a15f42ec41e194da00140bf81e104a6084a131c6170ce9094e2a98489090e30aa116c17f0226020403280c70ce9084e53683c9040907c61cd817f050a0d8427c8041050e21042fd82a10ac20ce416888cf18b90786536857d18bd075e1cd828502fe0a1c1b0834309f215820eac7fd14ce20a41608a3305da084c2de408988a20ce404483d307a20b44141409b8eba399c32f877913e21cbc71f81d51ca21732003c09b14ce001c00286e1143226dc3998abb05a218dc48682c303ae065c2d28a6b0a160c044498673168213d424684ea83af299c31b878104a90436533865514660a8a003c1d70736026c5338781000e14b4383808914d6019430a89b71a662d32003c1d70736176c6e5809b000a0ac46798a6b1b2238ec30086e1136e001c6bd86c1184211440fe876d1bfa175c0f085a50a4e39bc0f88c770b8a19843ab8c131776323c3bc872f045a11444db86e114ce22646ee865514660254441810d05a22aec3b387610ede1c7413489471a7508b624a81bd027a0eac09b865f1cce1d74725848904a603620f0c56d000a29ac0038c211bfa1b040328e3b03ae0e6c04d82b1045a122c246867303c21572116c1f11b9635ec0fe8d910eda175c300839b0bb633cc73782051926392c63b85c50cc21d5c6098bbb191e1de43978785027a08a404a83ce800f15b400340dd8a2a0b72003c39b08a219445358c2108a21f7c42389b70dc2026c5338009073608b42ce859112d602540868263000e03742e54263821a25941e8897706660d0c0f98521067108b6535839b08a2043c10281d70aba07840c880a5045a2aa4228839b1a16220c1a283430eed08b60028205137508a62ae847907ce08a20f0c4510c2e210c396808907ca0f4204fc29f013d075e04d8a670f020784515873d0dc226dc66f8a83109e1c242f789ab03ae265a0f0c09b000a0ac46798a6b14e616942d38ac51cde37f471d860118ee08b404d800514d629cc2d28c770c0238ec2d38dfd1cde2b141588cf3051a026c4e489b714e616942d38ac514ce1e0442382630fbe1c240f086e114ce15bc22f893d18320af44b8894712860374327828b0d590786228839b0a9a025444183cf06420ccc0f0428d8d8215b40f7422d81261b042b681ef9b9635ec0fe8d910eda175c1cd85db06ea15340f88e4b0b8a19843ab8c131776323c3bc872f0f0a04f41d581370cbe399c3ae8495113237741f38095079d07861ec83df104500263fc891d0011075e4a3897c813729ac214809b040a29b400281d7090e151c30b89ba83af299c0f7809b03ae18dc2d28a6b14da15f4238815b0e7a282c2998b1303c107be5338a6b14da15f4238815b03ae18dc04d873d040a00142998b1303de065c13581d308362a6c17c41ef83ae299c31b8a6b14da15f4238815b0136))) (q (q (ReplayFast.packedGroup 6 0xfc007808914d6025c2d2854700c20a14053809b0a8614c42fd81cb0392010414282f900c6040c16c87b7181601ec22881008137286471d804118c606e40df831b09fa054441089a9127a0bd44a480bf0135018600780970a8614c42c8859d14d60194044803f14da0b943dd8ca500c2101c49282f880c329ac003804114da143c002828502fe0b94032800f0f76329421484870c2e17ec044803f143206e40df84fd02a224f406e8a6d0a1e013c0e9806081bb040c17c4097800a33cc158800718c617f45f982f70cc21d5c6098d9101ce32ac53586c1000a33cc158800718c617f45f982f7032a19843ab8c1302fe0224032800f01b2037407282f50eca03b406387bb1c96364473781e314ce07ac36f869f03ce103c01f85850c0237f450c8e3b198a230c077817f00ca079c0f180d900820a146238b31012e0ad44bb81510f720d0c19d834701062a340e4839b074209ac62d87b70a5614ec085872481df35ec616822b0ec6246c4308b630ef223b463b8bdf0e5e0e1c3c28475048103b6002817f0b11039e0038c63000a17f45f982f7118633cc64a87d318a50396245848d04c5037601f8005000e05fc533800f14d6019406c85851432010414281b9037e0c6c27d84f9014a0b442738263010604540858377000a05fc102826b162a21ea06cc17f14da10a42438262812f1f645984089800a25ea007c00501122144007884714d6025c01f8a1900ca16442ce8ac502fe299c31b858516260ba436d80c109ce265449b82d118e2185c42084d5017301044c88351152613e45ba4097807e02244288a6b14320194427884d14da10a42be850f14ce11c453f86930c6e30640ad8b130db6218c4ca8937127a0b445c48ca5116d02260078089012e02e401f8ac514ce16142ec40bf8082227418d40b99af607f40038041000a169401f8a191c76169c2c8859d0562318c2fe8bf305ee1984142817f118633cc29b857d0aea1d5c60986d5013623f453580b916a622740958a49023e1eda05cc041113a0c6a053c91b05f1026e7258d7b0c0237f473782f711ce218463b8c9118a632546c1875110ba0fac3978785027a0eac09b865f1cce1d7424a8c2d0151025e0038041001e169401f8a190b4e2b14142817f11f22cc4049882111ce054436d8517063621b43dc85e914d60ca419d846d033a0dc41f787b7038a329440488428113003c01f8a6d0afa026c2a58a6b0852143c05a8a67017e02240638549012d0226002800f007e29ac536850f0b0e0b94044409b94da15f4002800f0b4e00fc53584290a1e161c05a806509ce156c04d88ff163623f405380c70a922394031891b1a0d029e02082248137019427382e50a1e15f42d388e710c202240638549012f018c68340898b4e17ec0e9810305f1003e5358005000e05fc102826b045a005c0bf800f0386315201fc005000e0a140bf839b007e214404b809b0b3a1644293884714d60104228836101d6043c27e84f90f6e06fc0a880a50112096430b810901ce158405c806e811311441cd8841067202243228c008137025c1cd8005007e0364003828502fe299c427809b14d6081429e852d050e09ec06e8361150613f427c81fb17e9026e01f8005108e025c0bf809b0b11025e1cd8005007e2144003828502fe025c4238a6b0082114404080eb014e281c2948361021e13f43db81f1037e317430b814705a2039c03740a7800a00fc04b85a5108e03643008e3b0b4e37f47378ac5056233cc2b68a6b0d8231dc0f74097800a00fc06c8a67109e29ac11682e9150629ca01fc39b000a001c142817f050e010404b8a07007e1144143839b050a05fc2d2859d0a520d8408784fd135207c428b80e514d500fe01f85530a5a09ac13d8361054213e419c8561119e03a201fc03f0d0229aa01fc005000e00fc04b8a0701b2029c0678dfd019635ec67982b118c617f45f982f70cc21d5c6098a67017e37744618c771922314c64a856d1cde180471d81fd0736176c6e58a6b06960204725857d1a6903a6168831a814f0e6c142817f0cf214bc1298360812f025c2288007050e0e6c0bf828501d216942ce852706c2043c27e89a914d6145c07280a681d3025c01f809b000a0e6c003817f050a11440208287108217ec33c82a1041a083c295836109f20ce43228c0114d5039612c80a31abe29c410e40a7800a001c1cd817f050a0d8427c8451050e210419c809507a1026e2b680050736001c0bf828508a20a1c1b0810f09f229ac04d80c70196010414282570ce60dac08489c501462f9a04dc26b04f61574110845b0542114419c856107a20cbc65940978ada001401f809714e616947378ac5019e37f406c86011c760ac46798a6b18ee1b040f740978ada001401f8a730b4e37f42d28e6f158a029c143817f108217ec150839101b2180471d82b119e631dc0f7403f800a001c0bf8097007e151c2a9852d04d609ec15081d6807f025c06c85db1b960014158800718c617f45f982f70cc2062c4618cf3013616942d388271cde03a406580c70f7638ec725860112d2272c63b803f1922314c0fa8c1307d20bd42eb80e481d3001404d80970a4e1674003817f1082075a072c2f71922314c6c88dfd14ce331464a80530ef21cbc3c2813d075604dc32f8e670eba125444c8c311bba374414c818f1301026e2b680d9012e) (ReplayFast.packedGroup 6 0x1f0c3e388eb08a2016c17d8517136e009c1028a6d05e20abc5328065039a1eec2968c67052d073653f8a6d05ca0ddc14082050ac6124c05a84b70ad6026c43d81cd04ed016e1dc8d0b012a32e402d41e59a0e036424484870a5a280c043884314c9078602c85ba83af28ac2518a6c83ab169c17f87e0839728b42c08005051e08141cd81a31909051e0828146839303f449e4005800a29920d4cc4d0d823122089c16b0352044a077c861181903b66fe876d00a603b444c872f01dd07166488194838729bc2b68205192506be6ee85db187106b61bb8354808b01141c641a99c762302005c3b100150656331818f8f1a1b320c0c81d134905b64da8c6f134d051e44c814682c738ec2ed8ddd01ce1cbc4b980c102c503be3c2849501dd058e24a8160828f1cbc24a814682c338ec30081bd01df1d74079810d026e0eaa007ce3b0c0206f40da800e81cb039435e80ee827b38ec300813c828f1d740de800f81e20434007413d837a06d4078810d043504d608188e48257126c54440698cc601a2091c7f30951047e227829117490456532876b0879044e73482a6821b399c15340f39cde04f2078ce6f030103be14481ac81db175c0d640e78eca1dd2072c2890ef1037653688f114c903665368b811a0d035e6a689b5108e240c058870b083103066ee85db113102fe53682e50a1e12e205cc2a1102d02c6386884b134902a60e48122814f0fb43d140a384fe05fc0df409b94d60b6c15f408f94d6143c02a83150491022659486e880f726f403d80d680d31e3422e406186b63742028ce67013500fe4db86b6800f0b7c30b4005800e29bc5338005140e328a002c00714ce2d9c5358a6d0a1e001c5378a670e7a0a14172800505d6023c2018a071afa1c6c5cb837914ee1c8c04e8929124a01040328451199a2f945f682bb05a20ba40ac8a4903ee12e44a086070d3500de43d82b6800b29ac53682e51b22372c726800714de299c39e800519e638ec5038d7d0c862e5c051838f015237f401b800714de299c39e800514d629b46be8a07172e0de417280a7007e34b4028848309c2121412d861700d218c2028ca6d0a1e12ec25b813902b2235412d845100a100fe53580a3057e013c00187b7014e26d453680a9000e29bc533873d140e2e5c172850f050a05fc2db81db0cfa056c0ac80b1093212ec24184e30c2e0db40b085b1173500de6bd8061006e23c44288301066e2fcc73780890bae1dac63182f70cc21d5c6098bbb191e00fc72e8e5f09a202e2053c00514d629b40038a6f14ce1cf46be8a07172e0de40518847015237f471d8d911b9639344618cf31cde02246318c7706ce27d40ca8661066e1d5c2eb8c1301720074491858f17e600fc64880a68173001467989f50cc21d5c6098c7714da143c726800714de299c39e817f11861edc15f8223009e357c5f981db0cfa32440ad8c53016232545d98053007d02a60028a6b000e29bc533873d1afa281c5cb82e50a1e05fc067831708c2244428e804d085e0c3c5a540a3800e29bc533873d140e29b45cb864314d60b9428780410145029e493805280c3114402080eb000e29bc5038a6d0a1e0a140bf80a309560afc0ff835309fa0b4403088b08147001c5378a6d050a05fc00d8157097203f405d8bd30726337a04dc1bd094100fe6ee85db007d025e047840307a5022650e870914de281c50e870103ed01ee3808d3280d709f4137406185a21b845038984807f1dd410a400f82d60eaa003c00500f61694737800f0a8e16442ce8061000e05fc6c888471af607f453586c10eda30846fe8065007e286471d88510562318c2fe8bf305ee198414288c319e6299c3ab863718262c4c5dd82e90db631dc3b28c9118a632546168d830ec601ac30080c1132a24dc168808314fe025c06382590f76028c725840f0ef21cbc3c2813d075604dc32f8e670eba1254054891b0111025e01f8005000e003c0308a1902fe299c31b8b130db62144423807b0b3a1644174806b0182265449b82d1127a1bb43008d911af633cc1588c630bfa2fcc17b86610eae304c5dd8a6b0d82230c63b8c9118a6325461687631b0607f43b68765109e213460c85a51cde150c2a38c211bfa019471d828510822c6405c816d08161de43978097129e1eec3588340812f392c3c2813d075604dc32f8e670eba125441f80a88113218444e88ea80d729ac0328041050a05fc53684870a1e1eec172861714fe32940358377108217ec25582bf06e611dc0e9889680f70184002800702fe36444238d7b03fa29ac360876d184237f4032884f109a00fc0078a191c760ac463185fd17e60bdc33088c319e603640728a670eae180400485851cde18dc60c8c1316262eec17486ed0db6030463b876504c626546488487127a314c725897112de3254115891b10c228cc32a86850f1e1c72030c005000e05fc007803f0562318c2fe8bf305ee198414288c319e606543ab8c13143202246fe8a6b00ca025c2d2859d0b2214c429385470a8639bc03080a701360bd403d80c70f760be40318e4b017e32546298c77192102fe6c881f903d207946ee86010d8238ec65587650eea1cbc3c2813d075604dc32f8e670eba125444c8763185a11443de8c4b188e1edc4bb81a31816155203dc00519e60ac40038c630bfa2fcc17b81950cc21d5c60988c302fe)) (q (ReplayFast.packedGroup 6 0x1ec5328c770a2e318c1b38b770762230c5fb816717e6304c17a8c91020a065439780530182051c24a8e5d1cbe069c08984d3077a06bc2d881cf03510696535845102b30e7c04a896507a2043c0aa82cd11650556002809505020efc09fc4fd136a00ae4db804100550356515800501a600945b380950502002c5368a2d14d60b9458785810dba1f740a6843108a20b344598a0301aa04fc140815514c904fe0c5813f000a0a0420180bd15da21a45f482e911d62c4c33b864f0b7d04fe0058a2b14da29ac15f84ab007a040401685e114c9035600280950502280c11a8431059a11445368a6b05ca0354140815514c90356472846d039a0afc255803d027e15e204eca65145629b45358507001628b41728b0f0b02044406a84e1192e056453f814d013a0afa0acc02516cd03562c08a6b145629b41728111032e0c1c0328cc081770a045368c970176080c586404d88da330c4b68921009a21a459940bb800a29b40ab80bf0176035411c400b94d60c04005415594da032c30b88b302b201a641a80a508e1002e5328b0f00160de41ce8a6b145629b42c083030a920564238836b014a0a0441a400b90a2002c4288a2b14da299463b8005196201a44788bf28017055400582f482ab38ec002802514aa1144535815506b236942348851161e02540d28d7b06420ca453283cd165a1f742b981f3039634ba0d2c0d3004a29545158a2d0bb637746e581051bfa1cbc5368d911c9a2eec64780c1028e125436481a7022606bc62488c9034a034c2368a1d0e121c045a4400b98ee001465883b100160f8c1f48cf317ee1f6c1b34069876204545fb8c1319e61f6c63188c300d10696535846b17e6318c17b8cb108da034c0128b0f18ee10246488bdf032a239467988e913be085c3f9867b0f8505565328581145a28ac5368a6b05ca241c069802514aa176c6e588511bfa36446ee8e4d161e143c04a8155145629ac536850f0b0228b417280750b1e013c568836e82ab051c3608ad108a2323c1b78bbb009e35ec28e832106560ca40ab83cd017e1f7405d81cb183904fe016810081a729945168a2b14da29ac287846105ca16041cb890700ea07542c08a2d145629b45358461072e023c00282810036008c0d280bb01aa034c18788b31669034e06980050502033c653825f1669034e2c08a2b145a0e5c535801b00460694069846114da0b944838155098e055c411813f03a6077a0eac2ff0275074e067829b0542165c223413b9046013409d41cd80e631aa04ec0650a3a0204434809d1085072e440887f1121044e62c878901e2044c1d5414d88a20b3c685814d06f106965368bc31a5602fa0cfc03b03ce028a0c5c4c5118a22cc57582be826b001410086fa809722cc02540d181a208ba08bc595052904465368509090a2912034cc9100d1037614784fd00821ee206cc1a503161afc6588348816b29e45a984f9037500960128a6a80cf00041bd405b979e2f8a012ca2b14da00942878a6480570d3c255814f142e067c11c402593d603642128581145629b451682e5000a016c06c8025051e27ac05a803b01ba021c033885105fe00aa06ec5490852299205ac0d910a228ac14781cb14da28b417289eb0b020afc05a85470912121c2a8852d0c161bc421a85490082021c03388e7103e0cfa05ac111076a15242148a6480bf040402f802d06dd00ae4738453020200b409a4025851e29b45c0814f016a14b42a985ff0f7600ac0688025037d036602d81cb1456160406c80dd000a08141478a6d05ca16b45c080b5090e14b40c38bfe81bb29b4172801b003a1c4c53240d981b229fc53240d988c228ac0028a6d05ca27ac2c080d901ba07340e58581145629b4172800501b2037415f8205008212ac04d811714ca17ec4dd81d30a8e161a0e6c46d108e1d1420f809502730e6c2b687ce822f031c065845111c204e41a940dd840a0a3c5368b81016a151c63640d99456016c0e589eb0b02009c59387f308a22994020846d14da0b9421487c115fa0afc255809b09ce0d4c23f8127125102d61058087170214b4501405b873603640e68a2b000a08140e58a6d05ca160450e89b703c203640e689e301ba07540028205039628744db8d03016a14b402d81d7095502d651581cb016a12ac08b41e19a061a4c25c805b0a5a12ac0598b7a83af02ec37c41cd9456128c536405b945629b44f180d901ba016c0ea8281040a045c2a38489090e185c1388a64822f28ac53682e510a226dc0e589e313d62c3c2c084c1096e056c2ef8b130c56306c5258a4d113624fa06ec005167a0544228824f1309036600289e313d62c3c58280dd1456016c1848a6508520a04102811701b209b42948b05000a0a042a482c5105e19fc0a88884822f28ac5368a650a1e10a414081cb05ca16040e6854708e202d425581d70c2e29fc08b41d78a3e074c1b941cd94da143c21482051682121c16b8a7f016a0afa06ec7dd08a20254140820511060efc1e840d9818e152202dc705145629b402d885109461f6a02dc1cb145629b451682e5161e160402d85a50a8e1f6c17d884d109e145c06e80b5096e0364255815b08da1fcc1b985df03c1016e5158005050208145368a2d05ca16040eb82fb0a2e07942c08a2b145a27ac0e581d503ae009c002828114da0b944f18a27143e2c3c23687f30246) (ReplayFast.packedGroup 6 0x21dc535800510d60e7c04a8b3d14ce002c00382010406210c04e8634800f028c0078a6714d601a400580070a16065c440887f000a2cf404a8281196208c405980ad039e15bc5f98cc503b2043c433803f1af621240ed80590cfe204201fc00f14ce21ac0928a6b00d233cc597800505022cd46628cb1000e065c0e78bf30ed60d241ff8c131b222eec6fe8e3b1bba176c6e580d907d20bd4082872f167a22040058095046215bc0ec801b003e163c2b98243047a028c285887f1752236446480c1092a00fc0028095050202b4059884903b6016405d403f8d8211441808c49035e06d406e8cc7165200fc02888c10dfa392c68d82a105ca35540d6410f98ee0452051c0071995003e0078ccb000d010e6b5802f94d6142c017400f800a2cf404a8281021e003c535828110d60254440800710fe0e7c53383010086002c0cb828108a212ac1bf837d19da288411f8573198e264443d859f04e5010e427867f14d6142c54680590be6028c6a9807d0086114407a410f847208bc0f0809c8147213c02c804f1aa6204415f8043059e11444fb400f800a29ac4358881000e21fc33f8b3d073e15fc007856f041a299a007c6d901ba142c0cb809505020014118822f040e080c2ef8a6702b61b9c376800b14da019458688b3097e18fc168893b1312003c001804f014e0b042e385e4801f025428e845107a1001e4358a6b036e220443f8005167a0e7c0038851108e213c589800f012a29ac201851d19c212ac3d98a7f03fe1c044f9400f94d208345334007910221fc0898125110221fc6fe800510d62cf42ed8ddd1b2229ac6588dcb073e07e44d289a9126619fc2f58c7718c60d9c67983b117ee059c60982f5020a051c4e68a67198a002c4338ba900a6030424a847d001e100c4998095050200141038201198e043c1178455089608fc12380730346010405181e916a6073443d816507ee001c2e1400f839e2fcc6488c510f2e06a40074147910221fc2f580050cfe067c631886b167a29ac1cf8147040e299c005804b0dde147452b41479bba21ac2ed8dcb19e6001465883b102ce2fdc60982f5024a37f459e80950502364453581f90462073c71d856f17e6163c6488663031e014c0a38d1b127e0b44533804b0a3a114467241b78096299a06ec9b701b9044e44880dc801f06bc089800f1c9904965358411019e238c140817f036e084c535841111c60a040db89a5024a1c24380857e824b29ac208820f033e0492109c9a50fc221fc440830f062a22cc5b8412594d61184220842f14ce012c15f851d05b20494672420f90d6033c1cf8441000a2cf404a828119da299c2b7800b0dde081c59a807d00820402106c00b0b321bba09ec13d1c9a044a0fdc4af04c907e64618a64824f2d84093836283eb0814537820703c21ba20afc571046a057c1e841f3824e220a0f8c14d110507be53c887b0a2a34c20f5c9fd14dd079653782070c5a07860058a6683af21dc53741d594de1d3c06883c316c1074e1008a6f0b4a15b4246839b0ab1073e14082fc839b116c17941cb8dd2034c2d041c994de1b8c0058a66834f29bc3718c9d0f6210c20d2c00d002a33020acc00519b22cf20a6c3d1118a2b9c4eb41458e9e27ea088c7db134a13f43d5402b89fa00aa07ecc2114d503a64bd8a6481ab029c53340d394de002c3f440d194de002c1e240bf832e11445b28b670f7a2cb205dc709102102ce05980af166902b605b8bd6809729940bf80050096299414080951972002c501856f0dc602b43a9861b1a661f02025ca6500ca012a056c56f0a19012e0028281012a32e4005809d000a0a04103800b00950276103856f0a1901a60128a64809702545018d2311662da43168634804b1d3c00280950502002c0128cc700d2012c0a7817f1591012e3a787f30502280c0058205182e080c1008b690da621fc44086ff013a1274376804a813b195c16186350575012e0a88244804b29b4172874f000a0a04025809502ae143c6b787d5097a012c3a78d6f14da2e5c0028095051e280c0568203004a210a034c0b701a1012e53682e5000a29b40ab850f097202543a7800b198e0a3c3ea4025859a10c2005ca2b012a03545368a2d013a05140058a6b05ca2c3c2c08a650a1e1fcc0258025073e277c435887f110217ac3e1845114fe05340ac86190ae215cc39180e9057e26dc12a81570db20722012ca2b14ca29ac04a8b0f0b021f7405d800b14ca29ac5158a6d0a1e29fc0128b0f0dba03542c0851d16ce11441408a6d14ae1a844378869116601a205dc005050229b43ea8157017d012e0698a2b14da002c5328a6b0a1e025406a82e5004a2c3c2c08111017621a402680fd14ca21ac02540fd8dba1f7447588a114b9012e5158a6d001602740a280d50b0229ac1728111012a02ec4348a6b0a1e0254183845114fe012c5d140d594d60194532409d813a29ac0328a64813b02740698cf314560014658800b14da28b453582e5004a3934587858116ce372c06a839f13be21fc4408e3b08a2069c0d281cb136e19fc12a85f71a06177c36c82d102b624f404b89c501f906965878a2b145a00945b3858114da002c06a814d13be069422885730ae20e7c53280e980820a0453582e50a1e1f040bf8a7f06ee341c15f8469012e2d4c07441a7873e176c6fe8a6b05ca36446ee884712d2)))) (q (q (ReplayFast.packedGroup 6 0x12c04a839f198e18d46b588b30c2e00ca025c011009629aa008c0f300220812037c91b1a6e084414e401194ca001426e801101d20a3c045806f0175022e2fe861704ea29ac33e80050ada0a3c020809508a2004426e8617020201dc05680d7095616d403283a90682022c0af83af08ca050434c805910f611b428283e106dd01be0028095051e11442b6839b017e02f40af80e914d60afc53287b7000a0a3c642804100de04c4071810709f606ec5e488510fb5041e0838a65009e046412e410794ca14540b48d5e81d305fc532404b8096299a05dc0430176010c10240bb830205741f283e707be0f64201839b0ada15ec074828f012a047c0028c8501762994087810714d6214409a4181812a0e6c2b683ce826b18ec411410f800a15b404a839b0a2e29941478a03021e1f6c53281e7012a114453f888d063a34ba087c85117960682083c9a909ca191a069c64903f23142068c04308a202542b6819280d315bc05581070575011e020828f03060c0427a86ba8087299402180d314cd010e068811d073e0254023804314cd011e068809508a205140a385eb14d6299c005804b03aa14740bf81e9008e191c0a8818114d9010e535800b00d2331c02140d18aee299a023ca6b004e15dc005828f0082114404a804b198e04045fc8047026a03445b482cd031e0b946b58bdb005a06c408783db001a005a109c39f03de295c49b4189851e052c0c44211915a19bc07a416397761974464816283f70a3c0f38c22819303241a041e5851e060c02084f50e5502de05b83cc8327008c0c94017818e005411d40118022005c0fd40b98b3a145405c41a58026069209bc20503c903ce14080051a4503c609b80f301e1062e002818a8397002c0e5410f8082043a093c095024e29ba044c00b01110096012893083b3002c0ec41ef873e07ba0e9c02503a5012e0258a6e838700940e1420f804a317a106c00515dd07ce0028af083e3001459e40b383fe02cc1a941ef85a2222c5964137826e0eaa0cdc055033505ae63b800519620ec209bc16b004a04da003c00714dd07a60038a6e80d301a45374089811229ba005c00b14dd03b601280ec81e700940794163804a058a0b0c02502c101ee03d8a6e83c31e545374029804a00a20eec02506e902ae0558a6e839b009426a415d804a05720dbc025162906d641a8a6e835b2d8453741ab965229ba0d4c0251611067e012855e831f29a4537418d956229ba0c3c80314dd05964388a6e82ab162c537414d8b3229ba0a3c87f14dd05164408a6e8257279453741258ea629ba090c75514dd04764358a6e8227280453740e9804a156206cca6f0eb221cc36e40d78b22115a066cb850f8e0332059c2d108dd01460bf81ce804b0094502886b000a02542b6820900a203a459e815108a229ac533800b11b61d4c59480b3044e0b3430b812b130d02ce56c88e680a30094435805114cd0096535802513de27a40028b3d02a20e6c228888305a226142b682050502025465c80bf079e18d41048bcb0956010430b82bf02aa04042a48303063a109402e802d04762a141f08bcf0361009622880050502025465c856d040a0e6c0af888307a202fc57382bf004a082401d86350c2e02b4080814100ba00b4087800d047629941d78005040a0a04143817f0bf6191c33e887b08ca0efc282842313c61ab2015c9b7143a340c1c14025800a15b41cd8095017e0a0465c820507a22b9c15f80b301b200f4080814115e2038c0af828714ce0afc01280b3000a0a0407e80d7007a0404016805d0956081409181130f5e0474428802b1a062a3208ec7af134a13f42d98a6482272b7c5e78a65150a13e40f7410f8a92061c54540f79502047206cc09503e1033615c8a9c804b0364532856d14ce033404a8a6b004a0e6c02140d9940a21ac53380cd0e9e002c4fd40cd94ca0014533800b0b4a03a410281971376032c0638615167a0544066886b14d6142c18084eb140a13dc4fd8ad91652239a066ca65040a16942b68197019a04d45a040cd8736099205fc1f307a102ee501839b178e048415f40b794060532059c02714d5028e27881aa813b01641bd406b8b5e29ba01fc0a3031a10b407e8a6f14ce16a40678b8700d629b460b8955073e21ac2b7803f14c901ae05180fd14de02cc1cf88df10d60634216820104060c642d480cf123e118c22088130876025407e8a6f14ce002c5c388d10cfa331c53283d100d602742008b0d09de22a2059c18d01fa29bc533800b0b52033c5c386e88147028c53240ad82021aa407b40a3814629bc07e409d88821f2404e8d7e8147299c07e80ad014611041cb84f50dee02543a7800b198e075467687bd015f0a3c0c1861d188102b604a874f0016033c374887f1102077439440a390d6014204ec0cd006a0a3c04a894b154d0146502800b028901165328a6716ce29bc005845108621b8c67283fd073e025c68586ef040e0764427888110fe02544b285730ae20a040bf805114de299c0058b6708620764427817f0dde081c22886e3073e025c0b8888110fe02540038a6b005e142c05f8ba30e1202dc0a480af03b62d0402c84d9178a0112028c8910f8216cc3db84f918aa21ec30b8274808f29bc21880d0807f080c1008095032e11442808cf91166185c4908c1e801f065c04a850104220b3430b8046800f) (q (ReplayFast.packedGroup 6 0x29940048a6d000201cc048806114d50006002828f011a299c3f9800914da18e402d89b501620eb42be80030c42081c561820b045e0544535808f05ca1184432850f116a1eec25b8655000212c40ad8c8900b22eb445c837a80c30eb42be82e508c20fea02dc11b018a0a3c0468041088a0402000c08d04120a3c0008a6b062e0744576804f876e032415d40238046214401dca650012010c0bf80b9006e019465280d7040a01040278005008213f4228835305a22eac01d404f869e1a3c22181bb089a139c15d8b530212073201bc0d7011a008400f8041051e0dfc1be863b03e6159c05a801116a600da011c8510012008c02780d0804721444278a650e162f3c068828f005a010400187b7057e0c6c0968a7e803b010400e802308a22f9a027ca650082016c53f8381009d016e15f87c0809f27cc0ff404594ca0a3c016814f030a03744d24009808629ac004800509b90026532804f02f205dc0b980010006299c002828f108a0cf43b98827008a0eb418b82bb03a2021c0648621075e05b43f9800912ae25144ae87190d12311c3ce8a12808b013c0b9817902ee0112027c44914ce013c5e78705006a29ac5328317000a0a3c001805b02de0b140ba8adb0c9e1fcc436863d0efa024c020813300c226d40018151072a250c4a386ac80c307ec0df81e30ada110426e84b3178222d419983ee80bf3774207889880b72c1c06c405392e60392027c5eb108e26d44d2404580062c4c5df403b8ada30ea019c617006500d6001886d082500ce04a8451020100c60138a6a805b053c66b402b91f2211c022401b998a034a003ca6b07022682001ca67006a29940f3805302fe00ac2fe8007005a26d401d801d00360a3c04a88471352145c02f8cc5005600b40028cb118ee014c53285fd17e604544338007108e08144da89a90a2e33cc0b58bf71826059c01a81e702fe38ec19880030ada0a3c04a8dcb1bba176c0198601006229ac6c88cdd009e2ea402d80ec806700ac1cd8053005a0014532817f006a15b4147809509ba001c53681c303ba16742c884870c2e2104019839b0b6229ac02782e5117a0dbc1c5833880671144019405f855a246c32a845304222844678869880b7392c2e081dc80a700d40158007108e08144da89a9021d0146156845300dd012e5e78705037d011623688e8806b1144015809501e604e2019c2050ada254c25780b6806308cc11880db014d00b607e802b808201140038033005600c40a8814b136a211c359805b005a00d404a82190c690116003802b006200cc0a8814b136a211c359805b005a00d40a7828f012a014c00380051a9a00ac01889b5108e1acc02d8033005a05142f58a6500a20a3c662805f000a32c40fc800700f6318c63b8bf3192231440eb85db1bba372c0b5836717ee35340158031136a211c359805b006600b40a285eb19e6304c0b381950cba04140a8814b006a053c71d8095019e37f43978451009614740678dfd0a2e001c02d802b1b2229ac02282591abd017e13a829b05421144003807b14ca211c02d89b5051e0254015815f00961ef41fe80bb0371014e4968053108e299449680150d66145c002891714d6240c16f8b2701ea299c00587830a7e01a40d6807d0275014e535860312061acc28b8847051e025441582df14ce1e0c0d6805f0a39012e0d681ef1755011604a8dcb00a6030424a813d035e01843cb8cdb043e18d201aca65108e016c6a689b5051e025445982bb0c2e0b1403f85eb075e014413a8a670cfa002c022803505522c440ec817b038e119435786230b9d0116005892d0dd202b40a681c708c900d6533800b05420a6c33e83af000a0a3c04a856f03d6044c119812b168a1ab43ce824b049a119434a80ad055624746138934805b052c0a7815114ca145c002828f012a05e40bb8173000220640c38147123222cc15d861705c60a944a2856f046601fc53683af15da24b409381010f6e0afc016800317ba076c06a867d02b60552019c0071a9a26d40028031051e00d445981b5006600c401a88b3051e06d4003884700b635344da82d1126e1c5c1a1866a806700cc0bc817702e620640ec891903ee09e438b87b50eb61b94219403580020b34019ca67000e2994423805b051e00ac01981bf0f7a114459640338016211c448807b02421ba2018c035000e211c02d8a65019624845358303006100ae003839f005600cc5338121024a2edc49680450586203c1cb81e0808b0e7c5338033040e1e0c05588688067299c1cf800b0dd100ae1cf80cb03ea21a4055878314cd004644f812f0169001e5358451008a0014008808b00960a3c00382cd152612ac02e807714cd001e2288041008a03ac01580e9000a0044045804b051e025453380330156052c3c1800714c901de04a800b0f0614fc2b783ca80bb0e7c04b40338576185c16180330202076415f856f00ed0116015801101161524055814b14ca001c3c18a668057004400a804300560b3c022402b873a012c045804108a200440218005012a0a3c00a801301ee031c08088ad01d206940068cf702d2038433e82c50a46057c1d7807108ca1a6425582bf00b2246c48e805d0262011416880bb037607045e489b700560b8c428867f169e03ec0c640bb89f2310a045c203040e0044100854914ce002c374801114ce002c10080e9040e) (ReplayFast.packedGroup 6 0x12bc22880f30d8237f42368cc305ce042c15d82c5002e01cc09f8a39000e299c5368e4b0a2e340c69d8bcd033228cc0e7800902c5005600e828114ca08145358003003e09c400d856d012a07cc2c8859d0c7607c4052856d012a07cc5328065095e005c0398015108e2144228819303e2054422880f3050203f404a856d03160afc58b803d111e02ca010c843021227145e0400997e6002200fca6500ca07c405284af02a21144079828101fa00142b68205018e35b430b810902160f5c11384ab15b2007c445888f126d007e66188ea803b15b4102819f0ada02540f9859114d6167431d845100362144423801f0036211c4288a6b14ca0194002856d012a07cc22880f30502081400e81990322340c257802108a202542b68a6500e6064c53f82be8043005c4f382cd058e0f5c559401d83e2006c42388510ada02540f9859114d6167431d8a6500ca11440798281003a2c4c17480250286010454981ff01d60b340d986170022040200fc4fd00820d3a00eca6500ca00142b68205058a020437d82ba803729ac532817f0036299403284510502000c002856d040a13f44db82270e6a1eac16782cd07761edc4218aed002d006e0f88151000603f456c815911cd006622d889f05dd004e3db80ae801b060c04a80411a8a1f8c6b5400998ee04546318a6518ee230c0e2400194ca010c004870514ce00045368013050201b44e5874d000621b436289b70fe6014c4af87c301fa03344b88a23141a02641ca893f133a22541694001803a006400d800d14d6010c000820500ca210c3dd82e114fe139c05c82d500520ddc0e682bf04ba099c2c8815703da077a00ec0430032299c004801b05d20074426884f16260a0400182e9067a2b6c53580010fe61f5c4af864f004e1ffc04c8149000e11fc01088c50135007600489b70e0a269200cc009136e214469f4009803600345358a6700020024385870d00320074021800509b900762a48007006e00ea004c04100860a3c00d8a6b14ce0004001801d05d218e40be8443029629b401684fd03f6002408884ab057e27b4428884d003e0cf400380211525007600d800d14d600042a487c10956001c0118035108e2a3402a801d057500d60218a6b001a006c2a4803500060be42a4831706ae0edc15d8a51058d00ee0008a6b0956006c546403780b2015402b8067057500d653582c90a32054a011ca7f057d0086001844511fe23aa003c46d000e209200fca9702a6302404e401b801a29ac00185170036152441882e90e0a1c343208a65063e0c74221401b94ca29ac2878a6d0012010414785170002000c22880eb003e006c3db88a5114e269c5d5804a803f145c5358a670002000c2878a6d0012006c69e89a70e161c342f5833d0565006e02084fd01ba30fc1a7400d801a010c07e4013936e258c5898d3e801b0034147804100621332006ca67003e1fcc0218005051e021c10582c5002600345358001000623f427380350bd6006c0218005003e2994533812314d6000c006801309ce1fcc043820b058a00042f5802116260af41a689a3134a011428b84fd0046016408182d90b65006e53682e5006e1d2c00d87c3002e19b41d78b470d3a11b402c81030362020c6818ad1065a04fa01bc2c5000623f401a85eb001a004c02184e714ce1fcc58982bd069a268c011851700b2040a01ac00302f2016a011c00d1aa619a434e83af002d00865328a6b0e962dcc0a88c6501ba15bc01189a4803f0284021401b82e21fcc57040198e0a0a3c5e7802c8003010c5358a65000a000418b801f003213742b68365059a28a40274001800200144e68cb11af607f420a801f0032000c6fe804314d63644360876d006a2fcc3b58349009a03bc6ee803b0036000c5358005051e010c046804100a6299c0138ca500420b7c532884305d2052c5898239094e01f407f4021800200141478043109a213c010803b10a2014c0468a6701ae29ac3f98adb004e1f0c0208a6502fe208c05c80370c762d741e3823501fe0cb419a856702520d4200dc4ad0fb621946318a6d1c960bdc5fb8a6518ee230c6488e3b0cc61e945dd80e70e5e058424a805f12e6006c464403b94ce001414780430042000c535806300a6213c026846d11d60cf41cf884d10a22b2c0778035011a01043f98adb0f86009c65280610ade00ec535857d0b5629b42ef80228077068c4958051024619b40a8803b14222db45368059009101865768ae718ca2fac1f94053800604da028c22f158608e2026c00500060a3c021808d008223fc47e80f501f201f41308c84804300040028cb1006a2fcc3b583491af607f40018a6b0d8236443b6828f008602344e680410042007c382870b0e1a318c1b38a6518ee0cf471d8c9117ee230c53386630f4a34e40288a6514ce2fcc0018d911bfa2b5c3a684a712be2f7c20488c912e6014c39788a3000629ac0218dfd003e006407788e711d6017c428846d092a01843008a6d085215f4172850f009901465de8acf15aa23fc47e806300a20b9c07a8071010a0fc2030c1bd01e204343ae8e4b0736219201aca6b14ca00d202dc173177900d6061809e8003000442389b511ae000c47c803501622ef2000c00914da26d40018001160e02c4406805b108a29ac03582e508c20e5c590807480b726d40588003160e235c0b281c88003))) (q (q (ReplayFast.packedGroup 4 0xe7c140845100621f8c0208ba300ba28841668011006500de0048ccb000500360048003199600240018197005a0e7c0a5814f012a000c22887e3001a147410c8ccd185500d6535850705ca183a018c451073e0024685402d8002010a015c00100ed00a60008088804f00040f440258002072a005c0010015008e00086e8804300040da401f80022d9a00ec0010f05006e0008a54802f00040d5401580020632009c0010dc5003e000812080130474000c451002602542b6839b07a2223467680090002299410285a501e6083c0e98031001e0f942914013801200042d28a6b0012000400a848d091629940cb803100363294004800114ca0a040188017002a08140cb82770012299407e800101be142c01584e309ae01040dd80a90025006e36b82bb00722be200bc009006200045328017033629aa00bc0090002163400a848d14ca08141408197006209dc150861509ce32940db8a6b01be07942268046802b299400480010d0229aa004ca6b001229940cb85a50ada081403281a5073606a2004ca6b0ada299404a81f101e6114400e80a5003621444238021002a03f400e828114ca08145358003003e09c400d88471af633cc0028cb102d631dc0fc82370b8a2fdc609884d109e21440b38d910ada02540f985910b3a18ec03281f1014a) (ReplayFast.packedGroup 3 0x167c535830114ca142c0138281003e005c00889b711ca280c10680070c760bac01580350002259c1688a6d0fd6005412840018002069a006ca6b060229942858197004e00b400480050502299c0fa801d00360094135856f012a008400682a114060834228863b003211441cc8cf88033185c05284eb005213b4472846d000e06741238403003221ea001ca67003e000a006c0030b2a0032013ca67007e007c00140118012299c005856f002500360018281014500265328009029e009a004c00908a20034008851d004e05444db8212802300240178002801b0024001800d0b3e00dc0a7814b0012000c08b8197012a)) (q (ReplayFast.packedGroup 1 0xc0400081f5003e004c006856f012a239429f8a03000e21a403c400d801200a45334001800a02542288a670012002c011800f03120804174800d0b2a) (ReplayFast.packedGroup 0 0x18a65004e0024140800514ce002c535850b00ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800400000004000840000000000001000a020000860200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800400000004000840000000000001000a020000860200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800400000004000840000000000001000a020000860200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 54, 59, 77, 85, 87, 100, 154, 159, 174, 206, 219, 226, 229, 235, 250] 0x40008240800400000004000840000000000001000a020000860200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
