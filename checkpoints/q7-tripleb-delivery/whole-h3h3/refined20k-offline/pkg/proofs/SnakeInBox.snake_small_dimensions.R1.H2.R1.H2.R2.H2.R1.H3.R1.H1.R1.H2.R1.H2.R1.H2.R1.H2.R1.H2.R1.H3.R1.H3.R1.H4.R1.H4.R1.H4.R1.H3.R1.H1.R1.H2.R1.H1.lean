import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346284d)) (.fork (leaf 0xe618c29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x115195) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1101b1) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6565234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62744d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x11018f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc6d8623e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11518d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1c22844f89d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234466891)) (.fork (leaf 0x14624c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xea1941a825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xce595242)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e638c69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d239c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1de39c678c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be36c4f89b)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b235c63857)) (.fork (leaf 0x15e27c4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1722d452835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f23c)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1181fb)) (.fork (leaf 0x1822c457831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140850))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1d22a452889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac33863)) (.fork (leaf 0x1101b9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a224447889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b897) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239454869)) (.fork (leaf 0x15629c51883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xc8589310)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be35c4f897)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4c821) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233448851)) (.fork (leaf 0x15224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10716f) (leaf 0x122894)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3345688d)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6704e)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x107169) (leaf 0xbd5732e4)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c48851)) (.fork (leaf 0x20220438861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235464859)) (.fork (leaf 0x12e25449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x121812)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x15222414809)) (.fork (leaf 0x17a2d452835) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x19623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x109145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4568a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1be2844f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc54839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x123896)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722d44c839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11b806)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc59837) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c64869)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc758730c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45582d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3545a895)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2402803004003004)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1822844f899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0x18628c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744681d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xcf597242)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c658c7)) (.fork (leaf 0xf21d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2b44e88d)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x1e62d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c718c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1a233c668cb)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b44682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da394568a5)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b857)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12222408809)) (.fork (leaf 0x1722d44a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc3d802fe)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b472865)) (.fork (leaf 0x14227c4d897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22c454889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c66891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x16224446889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2cc53837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x120890)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c4e89b)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d459835) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844f891) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11e88c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc54831) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd159b244)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722644b889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1be33c4f88f)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x7506a)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e639471863)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646a859)) (.fork (leaf 0x16625449883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda19416825)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1131ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ee39c5b8a7)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c63897)) (.fork (leaf 0x19e27c4780f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2944a835) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11f88e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4781f) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xb5563234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc4c839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0xd4da2246)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1722d454839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4d897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1722dc5a8b3)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc59897) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc758723e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722644a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ba3544e895)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11718d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4e821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c234466851)) (.fork (leaf 0x18624c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xced96242)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc4087f)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2c45688d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f636c5d89b)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc357f2fc)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c698cb)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1be27c4781f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb8d6a236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021f42e83d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x120810)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee35c5b897)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2cc52835) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd0d9a244)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be344678c7)) (.fork (leaf 0x1ea1d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1422644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17e2bc4f88f)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a895)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14227c4e899) (leaf 0x13b846))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xbdd742e6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646a899)) (.fork (leaf 0x13625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0d416825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ca29451825) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x121892)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee35c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x19222424809)) (.fork (leaf 0x17a2d44a835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822c456891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1be2844f88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1cc32863)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c470881)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb7d68236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c668c9)) (.fork (leaf 0x104a07) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846e8d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16224447889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc53897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c54869)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc33857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722844c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2dc4f897)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10114b) (leaf 0x640a813024043084)) (.fork (leaf 0x1171b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844f899) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e234466851)) (.fork (leaf 0x13224444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc56831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c678af)) (.fork (leaf 0x1161a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x122814)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba3344e88d)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c71867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xbcd722e2)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1c234467851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744a81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3945a8a5)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d452895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc4581300)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x15623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c457831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x123816)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a224446889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x106a0b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c4e89b)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12620c09803)) (.fork (leaf 0x17a2e45a835) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c48821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc2d7e23c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1822c457891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xd1d9c244)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de33c5788f)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10e18d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x79072)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1822844f89d) (leaf 0x128649276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233464851)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcdd94242)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1622bc568ab)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc658523e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x114195) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd55a3246)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4e14b829304c10a6614d829887c328b450a43df8bee099210ec22d033e08721ecca950bea19421eac193044105ae0b58a94879f2a7c50d8b63142d0ed65218a9e874b15b454943a1925224c4555439991920e621cfc90f120e2aaa1cec20f11460e664668268872f15c45494299853209821caca950cb62cec32a437d86c60df451c83938f2e26e44bd431786320c5c130420f9536227c10788a2872321ac47f438d85ea0bec133438b9e023c42157c2af1b110e261578d86870f0abc6c24385855e360a145c28b19450e0e1458ca086ff0a2c64f4377851632721bac28b19350a3e1478c9486db0a3c649436b851e32421b4c28f191d0d6e1478c8c853b0a7463b4359853a31d21abc29d18e50d5614e8c7086a70a7463743518016319a1a7c2b318210d361598c0e86970acc606431b8566302a189c11f17dd0aae1558bde86230aac5ee42ad855a2f4215ac2ad179d0a465e082b505222eca184c2b5175d0c0e54887b086032a3427e42f3951a126a172ca8d09310b8e27c86c085bf0a541d842db8a96299439642d9952a0f7416bc5ef0cb10b0e54c83d304fe0b9a15fc5ab0b5a2aaa15ec04f009601342c6876315290ae66cd8d9d05030a0454c42af9afa00046bf42a997ce2fa4153c4fb15350a76635827318d90a3e64485fb19150a3663c8adf18f50a2e64b82771931048662b8c5518562b5c61640d981b23102005c00b18a23104144800b054a0acc628812118023044611800b0566047c628812118a630e461d8c2b185a307c60782b917fd0a2660a8ad5182d04866208bf715962fe2005c2bd02420acc60982a5180a0abc5fa82ab17ca0a34145828f053a0a9c144800b1e1e3c345ba400b80162e0a144c28917210a9e1538b9a853b0a745d4428f851e2ee2145c28b17910a361548bd682430acc152811f05560ab46138c29182e30446008c0317f22fc45ef8bd1057e0a441468bb117662eb45d08121173d0afe5e0858117790af615982a5023e30f461f8c2b185a0adc6118c1118060ae65f78be715922fa215bcc2d185630545688c16856b0ad45ce826b173d0ad61468ba08567301c13a8c08854b047c1578bf2823f0acc15a82a505220a345e18bc5177a2ec45d98bad1742047c5cf42b5855a2f4a159c2ab17c10abe15782ad05522f52157c2ab17c50ab65e5800317990aae5ec827117b50aa614582a5178d0a2e147828b176d0a3e14e828f174d0a76153829d17310a9e15382a91e1a3c2c5b942a980162e02153c289171d0a96145829117690a2e147828b17490a3e14e828f172d0a7614e82a51e163c245b842a580162dfa14ec28917190a46145828d17450a2e147828b17290a3e14782911e123c1c5b7429180162df2147c28917150a361458b93051a0a3c7828f0316d50a3e0058b78851b0a245c3428b85160a347838f0516d90a360058b7a85172e24144ca8f1709002e5458b7680130024589800a850f0024588800a850b0024587800a85070024586800a84f30024581800a800f002457b800a800b001455d800684ef001455c800684eb001455b80068007001455a800680030004559800284e70004558800284e30004557800284d70004556800284d32a445468aa684cf2a3c5458aa484cb2a345488aa284c32a2c5478aa084bf002c544800884bb002c543800884b7002c542800884a7002c541800884a3002c5408008849f002c53f8008849b29ec005424194f2002a11ec9f7001508de4a2800a84272504005420f8f7e001a106c7bb000d082e3dc8006840f1ed400342058f06000a101c77d000507a63bc800283c31ddc00141dd8ee2002a0edc76f0015075e3b6800a838f183c00341c38c1a001a0e0c60b000d06fe30480068373181c00341b78c0a001a0d7c603000d06b62ff800682f717f400341778b96000a0b8c52b000d05be294800682db149c00341638a4a001a0afc523000d0576290800682b3147c00341558a3a001a0a9c51b000d054628c8006829f1384001414d89a2001a09fc4cd000d04de2658006826b131c0034133898a001a098c481000504be23f8002825b11f4001412b88f6000a091c4790005048623a8002823f11cc001411d800e11c40024117800e11bc0024113800e11b4002410f800e11ac002410b800e11a40024109800e119c00241078006119400041058006118c00041038006118400041018006117c00040fd8006117400040f58006116c00040f188aa0022077c453001103961f7800881a30fb400440cb86b20022062c353001102fe1a88008817b0d3400440bb851e001205ac28d000902c61458004815f0a2400240ad850e0012055c285000902961418004812b09ac000409384d20002048c2670001023e12e8008811b096c004408b826e0012044c1330009021e098800480d704bc0024069825a0012033c1070001019604a800480c7024c00240618122001202fc08f00090176046800480b7022c00240598112001202bc0870009015603580008093019c000404180c6000201cc061000900ae02e8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x113600287c8850f0a1c22645698ad22a4a2e3c56b152517164528a9a8b87228454d41278bf62a3c09345c191462a6a2dfc279129d0436139810c86bb09e41ae45bd84ee18422ddc27100d9035606a8a92819b033454940cf819e2a4a069c0d3152516de135802c875f0ebc54e43a987522a721d6c3ad153916d61d58a9c8b6709cc2e74263800e098a174c2e915310ec61d88a9c8b630a1c53a42e785ce2a622d6ca17153d165650d8a9e8b1f002453e458794262a7a2b1ca1d153d115e50c8a9e8813285454f435788122a7a1a5c27109c90ab60048456813f0d5c04f8c5f18c2315c62a8121055a027c62f8c550b46315a156ca9301e631046228c31055a0a2660a854f182d027e2b1834b18820a241a58c410b0e158c04f82ad1866306418d851d05520c4415a852f06122eac5608bac8b0f0d2c6208563152630b4618809f05590a266158c3105120ab204fcc15013e305a2c2c1930b07091c1114581853e0a8413044df953e291434d84de8af32a4c39b84f9074915de47c8b5711fd15d666b866719b115c61b382608adf2a5432f82d68adb2a541ca81ad0cc609a22b3c8d311b62aaa297c52f177d0d2e1a58c488a47148c76a45658a463b4a2b1c34b18950aa61548bea8a3b14745fd456182fa19dc54a455f807600e4163455d8ca62a522adcdf105fa37ca2accd270dde34a22abce33119e38d22aacd270dea34a20f4c8fb03d212fa057c2c5015e0b1a2a3c675031609a400282668a73358c3b38d60893f34d46938af31a51120e46a8aaa87bb0f7454c4411859a2afc16443a7875e2bec1d34351873e23fa1a6c8cb118e2aaa189c22b043d0bb6536849e856f08c410c42b3846208640d8c1b303620982152c5150b190a762088a9e851f2a542fc84a0809f013c54c428d823608d40a0428b85da2a6208fc26b0905036643b887304c902ce47e8b5d11f1002e146853905160a3c1558c87053a0d34189800b023e0a941598c6718aa31a460a82b701b2305c60a8c5718aa2f9c5f480b30aaa2a4a06ccbef1806036460b8c570aea2fe206ccc1117fe303c6128c3901b23132189c313183e0d440908c34869b0d44090834d1872313c0058c688a733294657428d998232fc29c828d196114e61558c8306da0e0c1accca519590aae1ac85390696313c155834d187514e6632834b189231046318c5715b231521a5c2ab186e30d415b82ad8522306a155c29106263082148c34b0a72151c15582ad0a5e0a422a3c2a917d914e628e8bfc8a5f2a642978bbd09762eea297ca95177a014c5dd452d9ade001c6b8452b9b5200146d545299b6e0a8c6dc45279cb20d2472d45259d4a0f2475345239da2106c76745219de20a1c779434f9df2002477d434d862630941a7851d054a3002189c34d0a420aa418945218a3a2ffa154cbe705522a4c03b8be88a3f17e43ab86e08a3b2fdc28b8bf88a37315462b85bb0b6a09a228cc4870ad1141e54f8a290d12286a136c27d053e09b2280ca9f10ea135227ec797114d13ee2f7865689db13cc36044e992fa2d3c4bf44e7913a2a6a18ac18d155106b654a84a1035a1952186c315061a099a271c07f04cd13867198e3511ba2a6a26fca9f14262d7c50d42df953a0f4c16f440d881a2a7a056c325015a0caa26ec3c1028505ee54a817b036e194a20dca2b08362a7a26dc59102a613662ce826889ab289c4a88a1c89a72a741e083a889a315bc54944cf822a05d40a344cd83de04540e94197832e01b2265c0a101460982264c37b06f20982263c3b7077e2aa2178ca9906920bc2262ca9b0f32243443a8a27097d0a8e54e82a31531130e54d88a3169e22920a9c59102a61632260c38d058d12fe44f8a9a897b07c413344b98b6e16e455544b7937626dc4da89b904d216c42d98aaa896b3a3c4de8e908967236446f8268895f0e3417744ad92022ccc48144a98cde2aaa252c1cd158e0742250c6511529127654e83af15fa0ea224dc5bd0b7e2aaa0b4c4ef0ad101ae54a8a9908be0f6c0b582e702d202ac035826687d3222c1f444998d321a5c24ac7d104c9124632c8b1b0cad0bae1758a9888ab24e422a448b99ba33ca240cd2703ea34a223fca930af2160c2b7447d8f1a229223dca9d06de0f4c2374479914e2a6a23bc9eb08e10fb61b183ec88eb1d8c287869f083911ce2eb85ce88ab1da422a447188e22a72233c85b08cd11c61d38b0507550b661ed82d888df0e9c54e446d82a205742c9446b9d720a0c75d446995da0862233c5a1129d0fd639d83f488cb383c71044639cc609e4732445d9db61172230c36f080d117e54c83db05d50a161428ee488bb0a14771445b936e26d4555434986922a6222cc5330ad5115652f8a7c882310445758406889f113c2c9445384362ba410b445195261cec298856a889f2c6c2ca444b93522da44d6444982be09a2223c52d09c911162ef8268887b0664206443b8d1a173a209ca4d082510de30a874f0867198432c416b952a0f6c0b544318cc2199455542859dbe0a1477044298bf2269a211c763083b2914209c5f90db1102e34f869d04c90fee549873b0a6215a21fac74b033e08621f8c16d037209a21f7c651167e194a1f6ca9f03320fb21f1ca930e760f8a1cec39d15350fb620c840e87d3222413242ef85de2a621f3c28508650f962058a9e87c72a4c48b853f0ad1)) (q (ReplayFast.packedGroup 6 0x5f466c477b9c660cf471a44eb89d616fc5554779952a17bc4d781c30b951dde73c8e848eeb1bf41344755952a0a3c2fc87548ee7335c33a8cd88ee333fc683476f952a17b42e581c10dc51db654a85ed0dc207042e5476b82aa09a22e0c5c10dc51da669386fd1a5112ce71984b31c6917060ac81510b8106a654a85ed0dc607042ae416388f2058c25f41a7834e06a4130476583360674130475b99ae19b466c4755826a172a39ec6450cfa191c723864906fe1cf207fc517064903ee62b8c5501f603fc13347518b6609923a6ce1d0e9738ac71d406f80de16ea3a4ce3b1c8d1d0e6c586f71b191cf63268e730e6239ec39cce871d291cc62938389050a17ac1ac845d07051cbe37582688c2f184c30b8264890b341c68d41bf92f206fc4c0411f890a047a38dc1c7035e1b8238cc5971652164238bc48f0b3a1342387ca9d07761272385c59b0a16164a384ca9b0f3228e425f4705953a0f6c23747038bf2145452686d88ddb1cec37646fb953613dc35944f39526166c27983a48def1e6c54d46f5878200f416246ef8e6a1bb630a872c8dcf2a7c215829c8dbf289c54f841b0332103236ec489023d1b5630f861d04c91b4e54984550d4612342b546cf848a088a361c5090de61b6a35fca9b09e228e435946b98a962a4c39b859b09e6245c1d246b794721e644bd46198c3211ca359ca9b0f3219ea358ca9309ea166c1d246af8a962a4c48884f50b361cec1d246ad92a6255413246ab8f1e1722353c5090dd61a963718b3d0dbd1a8e4dc89bb04d1140e28184e48d430a9c549457186ca15c20bcca93046a01cc066417582ea05e413346959002200c4bc4693810601cc0cb468f846a04440a045438a860d2a346c95912b60992345c91315351a06489890d12222a4c1e0803d058d08161018205134d19f671e8e291c26386233dca9b121a12fa33cce171c4d196e6fa8e088cb3372c6f043699b96379a188c31106d1195e6968d408cab34b46a346538a4a345a328cd031a2d18066818d1c8a47148c679435386a6333a2a3ccb5199d14e61a98cc88a5f32d4664452d8a5614e46a1452b8a5214bc69745298a4a14b468c45258a4a14ac68245258a4614a467a452386ea149466f437586a60dd4665435386b60d4c65b402d801e0034135804b052600b2233c91b04f2119a21dc66d0306151a139c61d12aa09cc2fa85d90875128e3b584a28a4327bc4ee451d94de1eca217ca6f0e110fae537868083230fac0c84129885e04a2148c2910c010ad61488c45056a148462e435b85220d6c28e8c4688d711ac29145fd88d617f2293c5270bf9193e7468e968c9b3a2c74b464b9cea3a02324ce751cfd191e72583848c8b38c4720463b9c5e390231cce311c7d18ce7178e3e8c5b383c711462b9bda3802310cdef1c01186e6f78e028c230ae46eb42af9a9a0aba307cd4f055d18366928d388c17348c69c46099a4a34ea303ccfb1a1d181667e8d108017002c6754603801633a2300cc4506b50a4630082911839180660c8c32869f3ba41a743839dce0d3a1b6cee91dd90d667738eec813f027c6694309813e3342005c09f00163352155c3091971027e300835907060db404f82ab190918061848cbc8bff0c2465d434f9dd60d3a142cedd0509148e76685228bfb3b2c29145659d9215922f5cec70ac911ae751846a8a4f3a8423543899d3e0e221c3ce9d070d0e1672b838486ff39541bf44639ca6118c2938e5c88c7118c73342b99b320ae21bbcd9706ed0dae6ca836a86d336441b442af9abe0aba1aacd5d06a90c6e6ad831a8623355c18845399a5614be68a852d9a0214ae678852999b61496663837586a632ca1adcc5b05690d4e290852506ea0d6c63e8c5906a514966528ca68a43310c28ecc19185d0aa65d682a887172eac154434f87160d3c2908ef6869f0d3c77f438b871614742908ef48a3b0d3c77e446b88d63adc2928eac88d711ac760438987123ad42928eaa871311ac75f4387870e3acc2928ea8870f11ac75e4385870a149c730438588c639aa1bfc37f0a4e397a1bfc4631cd10ae61bf83850572369a1c2c52b1b690dfe2948dc286ef0ddc1bf82b91b490dfe2958db286ef14a46e0436b86d60ddc15c8da286ef14ac6d8436b8a5236fa1b4c36906d60ae46d0436b8a5636ba1b4c5291b790abe15783690a7235b21b4c52d1af50d561c483550a7235aa1aac52d1af10c6e1c3831b0a7235a218dc52d1aed0c461c283110a72359a188c52d1ae90c26184837f013e32041b54309994a32aa15ac2b506ee0da41aa8c7e856b329465442a9863614741548311056a0c2429745e99d5e0f7475845e79ca2393c4898a9a89af000c33a82bf0956135a275c8cb118e12a41cc43ab953a299c1d544839c6638d4270848289cb09c427584e489f72a6c46884fc89ab2a5432f84fa80db09c4039806c84db0004136447384e611ca25cc271010601b20cbc271032d12de26a8a9e88ab26d44db84b9096d05a6549853702d100260048454888f09c422342558ece09521eac22d07a91796336818318ae31542d485a30a8e03ec54943a7874e2a722b5ca930ad62c8c1cb45db91f62cc448145d182862b6c0a24437886e2a5204bc275012d173e32a8a948b9b196c54a440f881e2a7a203c407153d001e00387748b97196454a45c980021e1a141c28313f1) (q (ReplayFast.packedGroup 6 0x864569821e911b289c3a1460d953e106441d46098c1a18246938d291a3e2bcc689488b887e132420348898b8e05742b44887845a22160cf82228fff0d24192827d15311d0e54f8409168e158a361c6c308862a72361ca6504311926620828902410e164c4845b0d46263c3614377870a0dda1b5c3850c910c6e18d836a86130c24672464b813e339a1bbc7ff0c950ae61bb874305723762441c3771ba9214e1bb8dd289072a6c25986730cde120a035c3dd1539011e023806a8f6f042c42943078f3e0c1a26dc10b09b5026e04d87b68f8f1f1c54e47898f122a7a3f7c7ef153d21f605187b490f7110420d89ff08190c0603b83008a8f14ac2a34871922214cc47f486d88862a7241ac687106921a622d84550e820e92433ca4708ad03460688aa890cb0dc41b9826090c71a44204485f953e13241ab485d944e2a7a42dc7570d361bb242cca9f10de290c3c4485787720ea21bfce4706fd013602685b690ab0f1c14348538d4617844bd485193721e944d5484f841a09a2426ca370b61212e0a681330b99212611681ce906b13c441a48478456073a1c8c9110721211605380a904c117fe2ff864889770dd4401848b0efa330a029c05309762a52400c91111fd015e02b8059039d118e71b806390023914231406180c201940e7405d80ba018c0e7484395260e9458a84d08f0b198c3c248418d321a5c13240fb8042007c07d85a3152520fe41e88fb12222a6a3c5ca330b611d263a4837e860f1ab43c585c8860b0c141838aa8907b21e454d40b381662a6a24ac7d3092920ee54f83571602103a2a0c1491586051a079c0f30a82305c0908c410b460274615835a81e72a4c616854f182e03ca05dc0bb04cd017e0e5805f03a120e668985591a3634c241bca93185a03ca398c5410e611e9e3d38a9a897b07bc25e404f952a013c3ae855c906b220c289834a8dff349c69485550dfe2aaa419c00d053600cc416449f9a6e127c6898d1a9063087c5678216905f2544175c6a3135d0a2e54c828b15f20baa416c261099616da415c7830ed209a2414c91111f506261188142830b06140c48aa8904f02042dd4825867e2aa22afc0af0abe099a411c7ff1cf5130634584c08aa713d413445518aa61544132482180ee19ea194c32b15f20ca240fc7590db1117e028845e903b1a2c47d481b850209fc0b5c9b1167626aa023ca99152a011c1ed82eb007205aa40cca2712a2205240bc33515511a8639b84f90ad101de03b86a0901b0f0440642f191fe0bc240ac97b166a2602409c69b148a287a408c8df0d46203e001833704cd203601e814089830a54260447d9536243423e480b816202ec20847bd8f5617223d1c111046a072a39ec53f0e63245c47d43e39526124c1f146ef99ae33640c1818b04cd13662cd84d88bd3050404481428bcf1d74377405380a62a62079c12106b603cc620427784ee09a229cc91b124e2aaa291ca9b0f46170a01fc5e919862a4c01f8c2d0a722a5424580450a450e2e1c585e70f7a37fc7068df90e79191e1c587308bff179c323438787160e1a231c5e708c514ae2f485fe86231d0c188436b8e860daa154c5e9055214ac6a343778e860dda308c7430c210c262f48308855717a41554353855217a41a9409f8bd2027a329c5e90552194a294c5e9055214a2404c2a90bd214e2296c5e9055214b2403c2a90bd214ac6a048038bd20aa429143758bd20aa41ba435b8bd20aa41ad41218bd20aa409045258bd20aa42928d1c8c0f002c303460580161812293c38b0a4d11ae1c5846a8bfb0e2c2fe438987160e22325c7bd0c9519263de864886ff179c1bf43858bce39341c248018f7a39c23ffc7bd1ce51fee29b853b04c90496092810c8ff3091c1ea44db821e12ac26d47f791ca23842b147f58d2e1a6454a87570bf2081413286d5025a0a3a3f9c23102811fc649185b08fdf29143c4ca270f111f9619980b104cd1e9e48887a68673349c1008d2886670ccc19c8aa88fb32a7c34d8a470b0d1f5e1168218887b2a7c215843c8fab29142fc86e08b47315c2d18c548f9f2a543ae85cc8f9b2544351897e8f97091410f47c9922214f447d47c787821e6e1d48b090b690be611a80cc85ef0bdc17c8aa8854f1e6c15384be81a701dc25f40cf9526033c56380d28f8b2a741e083ac8f8701d40f881d28f832a646fe855a8f770a142f5845d0f751efe36d8b430db10a463ac869905210af615e85b68c071e444bc400b8bd2180c005877d1985002e184800a8f7b39b44ab8e6e8bd331e408d8c7a871717a454e42a98716010c15447bb9dde0d3a2a2c5450a1e0d2a05fc3d3076501162ba8cb0805f011401785b6817b02fc05e832a8f730d24499832e81e7315c0798c54841b08344d745498a8a152413247b780961ed601885b68f67164c099858c8f632a4c2ce848f0e2e1ebe59085c68f5b167c2d08aaa8e2f1c5c54947a98b3614242cb47a789f212fa3d1cb2308f11e862cd85090b25111e287844688a7092c229479d924a2a6a1f7c0350b6d01ee1f78a9480df01ec037420d841a269a2d3c5a70b4a2aaa3cac23104350eee54e83bb07511cf67058e1f1c561cf23c4c9510b591e1e12282168f0b197c13447839a4e1be469442b58aea331429742918a1e1b62090c29102420ad201fc38b007e0aa23c0cdf90eff373c6f2477d99ae) (ReplayFast.packedGroup 6 0x16742b549dd8be616ca2b6c56f152a09a4255856c93931a644e440c5808603124b2ccc312ca2a5209bc1370749276e0d0869b045608623c0cddd1532371c2ad878093b324442b449c98a2622ca4b2c80912c9271e1cc84f50985271611f8222932313e44c849c38eba0c4a4e0c1930f9526fe3bd82670edb38cc19b8e348ed7068c4d5451f8eda147c106876b0db1259624580450511203e7198e350ef6203c259444789de111a2a9c79712c9095e32886ef091504a6397889b0aa5049e336867504d1023669381fd1a51021e0e9808d010e0954093812904ad26f626c84db09562ca42cb49ab822204324d4c133029a173a4c7c56b008608044c783a49347210c268849702812686113823f043d267e71983351c6914f629e84890ad1260e10589ac9293123c13446c78f221e9a2dbc0350b6e0b5416445eb8d921b1c4d3413f827e1572136c31704d9030606086f481a317ac22e40c5858a0b2406280d08dbb244443586dc90e30f5c17b46dd8a6624cc48044bb90d624cc43840fb930603ea144c983051212ea157c6dd12920aba1c5c6dd12920e2a01fc289130600fa323c9490c8d196e36e865a85530a244c182a88c5b1b7431644658dba11921a9c28906a5194e14489830ca514a614489830a51202614488088a5b0a244c1852c900f0a244c1880690070a244c1880282430a24090448b9306122a292c98305121492303c9830c0d002e4c1800b19f63442142c949050911764a4845c933b1b74705499b930633e24ccc98319ed265e36e8e0c932b010c31f81408f3b264c3ce82cc9327247c24b85689323247c384496189f21cdc2bc81370ad115e639b8579132215aa3cec79d12c11cbe2f789bb12811ba6374872e805b00d401649918086263e3ce82c48f7725242fe87ba931b1204689408b822a150404581d086e30dc454c8215153a0f4c1d3498b9a6633fc328437186e22a724c4ca271535195632a831a90c72a7c5148862930f0d244998326878b0f140a042ad868a0ab21b8c37306e2132a4c2c7991289252676b8a4f1db118164c18cf90c09117e690849e872f117c54c4201874a2c5c1cb41fd840207f4133460d833e18323c9ca9b0f2625224c1cced034233ba4bbc957093925d66f882fd1be525b621d839492d7208c7434967873e11e24b2c9b91301195e32b8310842f091c422821692c70984265831709712586021856892bf15c41d4495d9372205207dc2890dde03ec25d495b848e08c404e843f0445256608d897a929f0f0c2da483795320d1c0288a9907b60a541734375851231042d1837486b70a241ad88369233342468d8918929b243406c85da9297214c6f449499536247c27c84e692871c9469e430181060c92035c5f9041a2a6454e829513c201ac4a4816b060213fc54f474389960ada291c3630c1907e61c681f905ed148654d84e716ba170a27fca9d087e0512180c20b040e1e7c54e8a99022e1a7c344840b03422a6c43a894508f2148c2e1890f06020a541e084ff075a14844a58a93045a09ac54e89430ae21d0c05086c2929720544ed898086b7168c1ad4949821e045c3514947953a0d8c21f870e928b2a6c486847892872a741dc8363075905161e085b4805700ec0158144928326b45a989ae927f046c08c89788e071d8c381493d8456067c10c4277866e236413b430d9be20c346f9493b863634c46a246f18de216f2455c66f000d192e08d814086ab244427c88a88637192c18d42af8c96182469082af1a6a18446a4862b06aa119442986331bd217fc6fe864d1c1a22ac32343118c960c4249bc64b06a9183e325860e926b192c157492f94421eb2495c5e109b109de13b826690df067c116888e8f7310fc3c3449986921ee402d80ba80ab1f4c24c404980920154192405b865e016c19245ad953e28b443785ac88e30f6c23849299bd61f021f0ca9f10ea0f823f9c03d0fe5249e29887370e5924960d28319010201b2490c5571c491dc669a849f0ab21dc229dc4b10a75247654e83c107511e1e3e58acf0f0d225644a8b6512151dbe3b78b2b0ed9246e3ab884104ca17cc3714919890234c248ac3c3077225da143c417050d225644b889512ed242e44b889512f124264d38b651351241e499854904ca1f4c48049058472223a481c68b121a1bd22a9c553153523f63308665074123e600282688bcf299434885e68aa7154c1ce48f78962226244dca9b1192226a346ca9d07821272309c0fd0206184c2eb85f30d1923d6532881291e707cc0f68aa891db005c00883168bbb1774374865f0b7920961a0882491d717dc2d948e99526224c58a86b08c97354c11c8d50813f192c04f88e71999027e04f8ce491cf335c66c8cc515ce330a36ece071c0a21e454d453b8a761b72346c68d0ea1238e4bb85af96ca25e22d4c5a90b5e09a2470c06b08dd053e0a7817704c9233e1ee83d3135d230e28a87b291772a7c4a88742917325ec5a6897e87db0fb454f48b389de0d2a457c05d00c2015c04b48ab9c3a3a547158e871c760dfc41148a79962151c6708ce30efa330c297446988d2086a414c0d910512296525858e9147293c21389a6914304540c181468d9f064c367489f8eb214c42c9489d845a132c10c489b8f2e148a449c8931525226654a8763051d224e27a859b09a1223643a888c9123349c0fe8d28911f)))) (q (q (ReplayFast.packedGroup 6 0x266c3e349a785462a7474d83dd133624f40cf822b0f8e24744478a6d12ae0de41bd83630ece132c73b8a930e82390c4d3893d0a6a29b43b3822b033e223c50b49a78a3a38946e38cb10556027c67f8d0b066a3334115819f111e3104090852f131e341c690849f132e24dc429800b0c1234f41b685bb1b9e37ac30d89290c5a3b1454c8a1a8a3b291454c830387ba0f6c54a85f9134e081410683030a3a1f7c3ed812d02620a3a518c72f1266250418d870b0d45286e25a8e830ab60e2c6f28ddc942f24cc2f845a998ae16a462a46698cd219ac55549958ca2195c19c8994940b048429749df9bfa264242aca3b140a34c4245800514351bae20b834110a9107e20f86ea924f1a0c4934335946229b20c2c33d066a06124e4c09b013209b24d1c95111e9266e21f8a9c906b293441a820504c9016602c843a93330a04484478193261e024cbccff1a0e180451d41c5846a071440649459c5a38ea188ccd7030e3362187ccff0a52195c4c6831083f324344a28b250b8901960328a1711e50196479830f00c907de0fc81f705ed14de29b89c8932b32c432b83110ed215162a28cd69067335c0938cd88c2717842de4307820e1a74309410582020414183460f8022003c41942b98c1e0ae249ac93505711846307861086db24d43084285850a0db21acc28506b118b64cb862c9327265c70f4991932e3872184c3091335027e04f899a926f352c49b498f99c626624b1c9a31525257e4c78a92834f069c4b1488b92be2a7224cc933093106564458a9e824b065409247798ef22a7a4adc9df15251e363c68a9a8a7b14f454949258356256a48cc99315250f261e48994911b051454e453b8c3e14ea2f3c54b0bcd1ede08987b6909b223454f47ff92661ffa3edc2a30fb51d1e3a3884c89e321dc278461993222a6a100c2011525026604c89248bef1a5c4aa85f70c310c0e1408302829f2464271412f825e053a430c6990a261d5c209459189561642253c1a500e6072a08fc4a7023d207e28a881e900f21842df40799526115435184f5040101c603c80708623201c188479d8f3a2a4a491c73f0e66116a426c9231099292642084128b1f29242c7479d8f3a0b22538cd310ca929be716874891530e6435184f51151019603284bc889b0e64351844d04d126f608d81ca8637043c4de42a985520c6a350c6a1152517c628a8a4d0f42164c3d986a3128226c42f887a509b129b6115819f043d29ae3198e2b0bfe38ec530c37f0c8f3a0c73b84b50c8d296e245860086ab28e41aa486990d22a4a1aec33106b9230625884a0917f22c426148b5918222fc48445118a22113a458c8b1116a2422226c7a50f2e113252bca4d0a2a1d8c3dfc5f90f7d1d364cb874d06fd2956140805a914f229c4cc499d9bf62672529c5591a6102ee05d832e93e712ac2cb4975953238941c589748bcb122c2f28cd8920b28e43c887a6805b02a40164185830a099a2b2c8b304c905364cb856482670534099855c8bcb32c42f2474198562a4c6588c410b460a222b4c4db04d1146e5498c41120a15a2113c227044503ee6158cb10a36122c00280fa8cb7371c54c8ddd0ab6196a2b4c53313e6240209bc1370ad1167e54984f90b3e1d044c74a5189960ada51ecde5143128ee27184811a6128de7198e35066a0cec55443c5807a0f12306c60d153d1926324835b1856039c43e4a358c920d6c04d8c2a946333140b38cc28bcb122c14485e519ad28ae6a48936944b0ccc1934277867a09da510c797115102ee02d8039807202ea50ecce11331286e3b9882a8a3730ac5498cb109160a243ad851a81030c640404125822204922a2c43b19b10c0618c830089e313c42a24a199bf2267240ec03d0311141628284e486170afc35142c5903a0b12032c30b11e5016602c80650651242e35184e88d0f1e64486870914721af44858944895f016c25745458d0e15123fcc09d0ff1285e19f82ca942b38cc71a89bf06760cd40c2408181020c92509c699088d06d60da81bd081907360e68adb039d28462458d08941731042d18524940f122c32849e9936a27a43514a0589c634c424583390ddd1596316838a88bb159422e4a019ba2379213bc8df04ed27f627a88df098527ee71489f99bf2267470c49f7895615724fac6a3135927ce2bf83a493e32a6413d82f505dd27be002882a8c0b335c66c86ef04ea049a157ccb10556027c4cd835b114e2664686845f1a9224dc4298de90c0a182449a86110c56119471282af07161dec3b68de50dde373c292893a93db389468f87711a9224dc4298d1b1a6218846f48d451bfa0c6c4cb8dcf0c5a37941c5498b9882162c44c44e39a12138a41cc0350281147e28f8a9489c7344c41c8d1b13150cae197832b04f6138a2ddcd45063501c603885ba909f014c44c47bb80760bec164465398562a4c62085a30ca51e0671586450cfa17fc1bf864d10463a1c74a83890f751de6210841508190b363c0899c85970b3456182ca8a5b14b418847398ef2213a323c64d10461ce432349e9952613d4261816f0ace075c1d249e785020c923c6c799144e058a136c26d04c108ee11d8341050d161604e822d0b091bae20a840e8b831bac2e0465b8cb2196a3afc78d0f79081e105820708f102e6342868704c902de05c80b70589163e3af858e93c7001426c49df891a) (q (ReplayFast.packedGroup 6 0x3120c4c189128109de115827683d7289c47a40bd95262444091853f00ca02f453288fa817b2a740d58123017a2a7454c81ab1612048c03281ea817b0e8c54c8ddd16123a6c4cd82e5085602f2172c99b1c4a33fc1d18b091d360b92157ca991bba2c241d182af085602f2157cb091c4a33fc1d182e4842f2a542fc87571d06390c47d838b1bca373c2dd89430e5208163aa851e83d70f6c54a8a9312220f742fc88b5095906ee3d586d483572a740d58295153106ae4cd891c82b70a7452785f9121104a620d8a2706ad048e54e899b024604a41bc837b07d504a63468a9882472a7454c83db13361a344ab8a95052a048c5498065078224440ad890111f604a41208a591406167c496845b0bf2233a094cec513362a740328123152632c4615835b0a8e2a641ed8cc30a5e263c155809f1a1a1a341768d3d1b8e002c304836d02b624441e984b5128e39dc1bd837912ae2a5474184f914723a6c1ee8e43037606ac28d82170252168c2ac8e13055d06ee25a8e831a7a344c52b8559059106d62fc820c82b7153c49e4123953a0f044cd893d024600f434784cb01420a641bc891c8247266c49e8dc71a7a32c4155809f19fe342c19a8ccd14da2b4c62081210a5e263c6838d21093e28ac429800b0c120db43b38a930e82265c2dd8dcf1bd624a430d862d0a6a08ac0cf8a9d00ca3a6c1ee899b1532377414a83d307b6156c34689471bca3a0c54a89571cee12d472186dd1222389447d890107160d2476283f907fe100c50781bb08461f5428b89e70bd501960da812312ae019451c88f513362a7403281b512ae0de4584837b024610140ad899b1612255c54c8a730ece29b20b0c3590705056e1ee815b152a0f6c54c415b94a22a4c48884f91472295c39782170a6624cc217876714d9048e0918a9d05462a4c1e08411007a056c0da837b06f22a6416982d505a2081454e8a9907b606d4584806502c22a54139854b07ba2a542fc81eb0c3e20d2102c42b060220b2091c161153a06d40328a3905460f0427c8911024600f437a8411018203243d3820f028617a43c88a9905460f041ee83db0b6e0e3454a84c90eba09d41398271024e099436a8204824705840914205825a173a0c4ca3913761a8c454897302da13b20adca9d02b62a541ed8a9882b701940b08683153a06d45848a39054609cc3ab85f903122a740da85f90eae0194341837b06f228e415183c107ba13e44888123007a1e9c10785c10f22056a0c4ca93120617040c485f907ba2184526820515321b541ed81ea83130a8c1e08411007a17e43ab837b06f2255c1ee823109961fcc0c485e902360df40ad82031532228c16982d10b6e0c5c05d415b8312056c09385cb0aba1b5402982711059048e488853f00ca2a7415183c10d422584021812305e6128c3f089050fb5058654e84e51d8a2a740da837b06f2266c1f58a9306d60584762899b153a06d41bc8b0906f60d8c1f58a9306d60f7429985f912ae06ac10b87631462371c6588c2b06b6151c1ba898f05da168c62080651d36390c2ac8cc31a7a3b1425a8e771d06384c15744e5952a0f6c54c4129952624443978933085e1d9c10f8239074a1674094442f8e160c6c1cc8a2104d10abe54c8ddd0ab60aba1f5c19f14a10dae4cd836b02ce29b21b5c99b153a0a8c1b580c112790dae721899b153a371c74d8065036a2c241b18e7714ae330c65882ab199a34f4689809f00161564305836d096a3a0c615835b0a5e263c68682ed05910c0e2ff867d14c10bb61bd83791a121d04422893c85932a646ee855b13d907ae54a87570bf229341478205025a154441a41b593360a8c48e4065934e28ec4ab81b500c906ee1e087bb01160cac0308267071a09ec1648301006a13220daca2711e90586215819906f60f040b3815b02c2174401a84c9062e020c21e81eb037606d42a042cb8dde287213bc8450b0501964cd8a9d05462a6474d8cff134e286c51d80651c4a255c1ed8a950eae0c0c52782e51bba02f62ad8dc719620aac04f800b19fe342c30483db19863334128852f131e341c690849f0c2218ac70984651c4a0f043dd8ec506c639dc1ee80bd132e24dc4298de91bfa2644715864504ee38ec1b586471c860dfa13bc22b152a17e43ab83c104ed02f61ed8cc31962094429783c109160c4405e85b7005a028c3a040bd83320f5c1e6837b09920c5c041843d0ef2105c4388aa9017a0b2a172ca991bba32c41ed8cc304a214bc1b183dd03b72a542fc875719860f043dd822b1c2609dc2ad8dc719620aac04f800b1a161824666898f1a0e34847628e4303b509de7198e35137e09dc08a85e90eaa04cc3f980430e4e1c4c2b5425182420d6c51a8c411856026426441db9a2639dc4c78d070ee2346c30888550c5624dc23288530c6637a42ff8dfd0e9a191a032c99b153a2a641ee89a7143628ec1e683db07ae255c54a85f9128226d44db8a4d040a21443fa87570e5e2a6415183c103b6187c30e86d50fb6154413885370a2621843ef87dd09ca132454986e5085e0bb41348031082208d437580650e0e0b942e882fd04a2094c26b41db952a17e44a089b5149a081442887f50eae1cbc54c82a3051e1d542e5812d04d21f6c13a850d0fbe1b941f581db02be19fc0c1838d0d0222fa539ca45060528ee4cd8a9d05460f041d44a1b8546) (ReplayFast.packedGroup 6 0x1e21abca950bf21d5c54983dd119e083417689bb08aa13d4134848f0eaa1c442b542579cee389471586450bfe191c12b837f0f0622444078e3a866b25242b542f3998632c41ad852f152a20cc24585f90eaa172c415826903d619ac62b849b18a90bb654a85f90eae2a4c1ee88cf08aa13444af848f0e1a1c4428f42e588362a542fc875700ee13d427786d50eaa1ce4527887b062e09ac4208265045626f42d942d3953a266c54c849d07810b1642082c485a30f0424e42af836e22e20e4c9530ebd06265498a9510c21d5c52685f912121e943d588bd0daa104c36d87550b96210438681c109122224134417b953a0f4c54c4123952a17b40bd855d038622e202cca93017a2a5403287d30fa201641398a1304c9016654e806515320f4c54980bd0f320f744cd8059153a019454c83d3017a2a4c3cc83dd1336048c0e4839b06f60de454c83d307ba0624157819904ed0abe4ab87d10fa62a4c29f8a9500aa0814509824083132a4c0c4890d0f3217120e4c67b12ae0b42091c2a302450166169895706c60bb41cd895715262a641e9890d07ba28bc51982af0836255c54a875d0fa21f4c29f807709ea13bc36a82650bea0f6451885cb09561ce452789571532015411588eb0236072c0e4814708020162157c2e50986284c3e887d304ca2a5436a8a930a7e243402a82af045623ac08d896285db0bb433d42d395261e64169819f01910b4e169867a85db2a543ae87d10fa6243427a84ef0daa09942fa83d909561a8c4d688b90ba6081c13441eb9cee32c4155809f199a0d6c297898f1a1a341c690849f0016182449b82b91bba194432a88831bd2186c3e08465132238ac32285ff0c8e0dfc71d867d0ef61db40f586ef0a590b964868a930a7e1c5c54a875d0fa21f4c02a85f914261b54132822b0a3e172c4758a4b0236258c0a386770f590b4e3e984ef0d5a0b4212bce771d0637744ba86471bca0dfc6e88e3b0cae1dec3b6825685a313d43e887d3121a0154162ca950bf21d5c27786d504ca23ac3aa85d30d4609a410389ac855f05bc54c83d30fa21f4c29f8a9507ba01543ab85f90266090435188b30dae233a120ca950bf21d5c36a826511d61d544b782378ba6085e4c18268840b05c40ac8505123507ae6ee8a991ba237942ad8a188313255c54c87d10fa62a5403b84f509de1b541328189152a1f443e984ef04ca17d436a894112de01542d94189868e06220d5c99114d5062654a85f50836255c02a875711d61d542e5822b023625bc39c8147039626b4527843b08022952091c3a90781030643086ad0fa22a5443080550eae17e452686d5040902f654e80bd15fa2a6205ec99b153a2a4c48e87c71d3601941ee8a99079a0f5c30c8cb10556027c0058cc3199a30ac1ad852f131e34343048d3d05da348424f8a2b126a377454c855b0c560d8c73b837b06f2390c549890d19fe24f4536854f108a1d9c62087410b46265c2dd88831bd237f431680c119620aac04f800b19863334615835b0a5e263c68686091a7a0bb4690849f145624d42ad862b06f60de449e88450e82265c2dd88831bd237f43168a6d0ece153c0cf822b06c639dc4ab8a93152a24343cc87d30fa21fac3f387ed112602f47128123134210ac0cf89570f3207640f2818908360fdc20b84150652205c23c41898456211c0e8807702361c5c4854123912632c41558cc3199a30ac1ad852f131e1d044cb85bb1526168c6208cff096a3a0c4ab8a951a2617e44ca8dd11bca0e2c7628a2707f2102c522893f03961074417807708fe136a060c73112021b741208349018210ac7128a930b46153c0cf822b1532156c6ee84b51d06255c69e8c2b19862a5448687990bf207640f2812308562a4c2d1819f1532156c6ee84b51d0634f46158cc3152a1e64658841b144e28cc36f88471d8a0c5c03b838b004e1c5c2e28de513e237441878cd90c0a27a44c141238246100c52289990649048e2158e2519623b141c586b308f2379403b8dd1039e133418783f7082e105466b8329015a061207fc93d15a629b2064c41b144e20ea060ce25096a3a0c6618a951a2617e44ca8dd11bca0e2c76283ff0806291450789090db20a0407f40bd92661cbc040c4db0899019654e8065052a2a62032ca9d017a048c0328903078210440c48e9b07ba266c54c8ddd07a60f6c16882d5096a020454e80bd0246019448189330959020648e887d0bb6299454a875d0a960d8c73b837b12ae32c41558cc3199a0f04208855b095a384c6e3809f0016132418b808106f60c5c26483c10f76104437a803d019203042f4838d09320ff40374081985a0d6c297898f1a1a18240d583490b1202042158a4f0f7d06ae62085e51a12348424f86110c56119465882ab013e34346848d21093e3b1471284ad069200f41e081c5046a174421e85e90176138c52789371296085a0c4ca9d03120a5454c4189817a2a741e0899b007a048c0328e9b03122a7405e89030246019449984ac831324742a582c514ca0aba062c6830dd21b0205eca9d03562a4c091853f122202f43508043078217441ee895716121cdc1d1857912c21a0c54c83db152a17e40c481eb04e613e43ce8065133612b447d823714c6297443488cf149e2414062826b14260992062c2d305a20f5c1d1837b0782132418b81a5081a1de405d841702fe))) (q (ReplayFast.packedGroup 6 0x298c496845b057e22aa02cc49d0e1e0f0c44a404f9532001c0158a9d00ca266c027807903a9013e4cd8a9d00ca00ac003818903aa0f5c2158199046a047c486879907ba0fb4027841b082e1054410898502c613340ee895707360fdc02c8349030a01fc04184c900620a3409188b880b32a543ae8957121a12b43e987d10bf201620eec49d0781013e4cd8a9d000e10ac1f6819900ca00ac0ea8afd046a2a54486879907ba20ec21e895706f20dec1cd8317039200c414685e90ba2013c05181d9110d013e0e7807700ea20842e28a2f146607744968939046e19c40518a950eba152c01787b504ce014c16e804f000a0cdc2f789870a2e165c2d5820083bb152c01881dd0ba108164418de8830b0ca4056833d04ce061401bc0370ba108062d2826883d737f43a641dd952a1d742bb872910fa014c0a9896c83132a744cd80650056001c54c8afd0332047c54a890d0f320f740c48933085607542a5875d11fe0774261847900ee11b420d80c910f61e8c0e6839b062e07c401881eb087617420f5c72910fa014c1ca41dd916222dc2f787b3073107560cc82350f3224f418980a30142132413680c902221dac41081d503a506260038199023e00ac0328a9d07ba266c54c8afd0132026c26489c901921dac4c285fb1161047e54e83d31531030654a85f90eaa06a451f8738810f0dec2648317104d01661208277006209c42644007953a062474d802b00ca266c043811f07360e8c1ee837906f62a642a5836312ae01e47628a950eae390c2fc8cc3121a1e646588e1300b2094429781c9188204340038a950eae043406080550fa21f4c1b189570bf208d420d8a2f146628e410084c900620a340a182130a0a0812060c0550fa21f4c54a8757021a0d8c4ab85f9046a24343cc898502c603041388291099228fc018828d028622e44bc89b50d46273c3f487e309ad001e2ed84ad14ba24b41688217198638941b1837b06f2255c54a87570f3228bc0ee81050b92001c39481a883bb32c41558ccd131e344c51c8cff1a0e346c42a8a2f08360d8c4ab87570bf208d43cc884104021324018828d0426284c2878c2d0dc6179411b855503ba315c0f542d182c6090401e42c5870a116c157c4ab0cde157213bc8410181090611a8a95051a050c45c8393024e27dc3514007952a1d5c2fc8109070a26bc52780070062098418b81a510f5001e54a87570bf208d41468143046e16943798671000e1c442e5423788b62aac4e5897c842f2a543ab861f09620a3a060ca950eae17e436a826504261d5406042138daa1d42102c7e70fd61fb427489b509ae1a8a100c271094e1b54132811b0b65072604d809904c1047e54e8a99133612741e0410d94c624e44524059952a1d5c2fc890d00b2293408684ad1212187c08f88bd0f4a22b42e586db09860704224410d952a1d5c2fc890d00b2293425681c9121222f45244087831200ac0328a9d133624f407f80a3014229b454c80ef0992067c4a3849d0786132411a8799019209b441089850d66044408688950d7a021a0c4ca9d07a62a620bdc95706c61edc10b41238d462044001832a81831a8c2fa8236817b04243d08939125a0e1203cca27134501663e980c1152900ae54980650c322a7454c8afd017a2a4c03280590e7a00ac215817b14ba298c48684ad1c8614fc74d8a950f320f744cd87570bf208144ab837b0736048c1bd837912ae2a542fc88b51c4a1d5c6ee8a650332384c21583ed1cee120465882ab013e330c6668c2b06b614bc4c78d0d19fe341c690849f1d8a29745318349152614fc005860900ee13d40c481050d5620cc140848b0602265c2648937057201e403b8a99083607340f781f103b20e34177822b004e088a03cc079033209da03ccc410b4614a432a88831bd2186c3e08465132238ac32285ff0c8e0dfc71d822b0e521c5426687550b9601e4157880e831313d454a890d05ca14ec16241238cf6171451786df04260c5c1358123020a06240d48711040224642e881270af61572091ca950bf22a4c420824110822a4c0b7850509a2257c36a8265092e08e4091424194260902102ca9905a106a654a85f90eaa172c334826883132a4c54a816f09a2257c24b87330e2217442b386770b95048e32585b280572a74169836307360e8c4ab8c2b19fe2a541ee8065121a02f4549853f00b212b439e817b031238943ab8a651d8a297453183491c863a6c4cd8a9906ae00ac54e8065121a02f454980590e7a05ec169895706c60f742568123033e01640bd8065121a02f4549853f1c861cf42568a6314ba2a741ee818905a6255c1bd83a307360d8c1028105145e389474d899b0352225c2bf858b12be1c4444c41a99c26330c6588c2b06b614bc54a82ab199a263c67f8d071a26346c42a875714ca3b1452e8a63152614fc23e84f505da262c2c4857f0b161c4438f81a906690bb667f8a950eae1ca4179420595322a5454e8a9300ca1e641ee82e505da293c43d83170b8a09ac420820514260902091ca950eae2434549853f0f321acc0b1853b0afe162c162889902460414388833480571d044968e130b46310454c8cc319620d6c2978a95055633344c78d071a26346c42a85f90f3207ac69485550f060ce444886ff0d92116c4e589ad12fa0a0408d838d05de014c015859713c602321acca931246) (q (ReplayFast.packedGroup 6 0x2874297848b132e33fc29482a9131a19521cdc3c1017d0e5e1e083b283fb07f414a40d580e603521c4c4f50ae50e163ae86ec81570e5c05582e687071e5c4ae435189b2210a0fec38306a207f21c1c43f07b6051203cc87500f10dae2328632847710d411d41f785ea0bec0fb429186f60a420b9c17502e50d8604d826083ff21ac0ff43578bbe26ec2744351852a29a41ed814483ef07ec0fb40c589ee03121a7c86b145e232c4c2433d80ee0fea19bc841103d0cd60b6859686471a8c4bf855308890c8654f869114ca0f82156c42d05590c6e5168250838f12f40e3826686172a7c34d8866832316bc48a41479bfa26446ee8e770322379470c8e2d0c8a17fc0a341ff9266152c2bb41fb83fe07ec133430389920eca180c36f083d0bce3be8a1c85db3a6c1c441a58da6115427a884280db069403642e58a2a0e643d28a4d1189071e03a88ae835f06bc0e386da85a7109455442d186460c8417342cb936a26dc18541d58c8e214c0ea42c9921a1254480423b877a08ea15ac547143a0ad44c742c58eb20a9212cc43f013a0962148c3db08dd09de496835084db2a4c29f873b0d5e256c35142598496221a12bc3630761094622b8b69081107f654f895109bd07e6698893683d71be447c81fc83b726c459e89ac83ab37a40f541879526123c2ce85c6830b38a46e8818482ef106c206416987ba2a720a7ce771c4a38ac3228302828f12d473b8e830716191c712837f0aae38ea097cdfd0c59000e0018a9d07b62a62095cc2b1526310432985a30cae1564187410b953e0d8421383e4809f23dc54a400380062a7402780f3887e21d454f404f952a27ac079804f00061a5c10b80d881e7013c0d080f30ece0c4a079c00310ea3b1454f886b021634f474d804f152a07e44f58cb10556330c6668d13013e002c14784b101b21a1467f893d1a1603cc68f86090a5e048c0ea8a991bba28ac2dd89470572220c6f484b50c361f043168e131322390c12b410b809e068408587670625042e02781f9000632c41558cc3199a2a745ae8873025e21d454f817701b203fc62081210a5e263c689809f1a1a347c3b8800b0c1234f451582b902563b144358e251d36068474184b507822a642ad8977093a251c1bc837b1cee294454987410b46053c6ee85bb0c56220c6f487c10c5a390c1c58de51b9e37446e3816919fe1ec454981a1021613e4447853d0f521aa435186b681f7254412c404f953a000c43a8a9f087e2a641e683d71bba2a540fc89eb01f6000c43c887510d609b414a8e9b152a17e43ab887710e61b542e58755153e38946618cb10456067c34682770ef2255c1288cff0a3e14bc51f8a4b149e076c20687990836105c02781470236085c109414787821fcc0a38a93030e19c429f8aa904f22aac52e873f0e590a1611a880c84ef2a54139821701b109b654f83630e1d042e11c8231021614f212aca950bf21d5405ec6d9017a1b820bdc09d0f2903ee54e800304aa2a5469e81f913d617e47418cb10556330c6668d13013e002c21f893d01fe29b462087670e060484712852f131e343468f8609024628ac15c83c110ea2d742a78a991d8a156c4bb8e9b128e1a3473b837906f6390c25a84cb152603ec2d1814f1bba16ec31588831bd237f4316838b1bca373c6e88dc702d21e6467f86a714721ec43db86a304d205ec3c94259948a2a542fc841d0faa1d5405ec155017909560018875153d09063b4820d867215120a6cde91bca0532100c4b30e910536494814c83f307e4100843f153908061008b09153908060fc8003084e21d443c829c83f3000c43a8a9e82471dc409187731439077654e82991239075667f8d13131e121442a41239a6a27bc0914191953237742ad8a3c82d330ac6618a951a2631043a0899481cb0e64339834c8007000c54a80e5153a001c54f8169153e0f742fc8a4d096e21644848a6703421a7c34e87ab13b609942a7822b0626223c3b38515096224cc2c6416994ca1a6c5238a2708ad039654e83d31531000e54e8003000e2a7c2218a45096d000e0038a9f00061a6c3f740bd935e083438d82688007000c54e8a9302d2001c05e8a9d02d20f7400380e4817b244454f8a45152a17e41ee8a270fde22ec4a889090342276c52c8a5f135e153c1158313111e1d9c05e851d105e2404255892d0aba19bc22d40e584560752001c007153e000c34d87ee80072a7411881dd078200f40a180e50bd2390c3f98dc71a7a05a474d8007153e291454a85f91d063b0c1ee8cb10556330c6668d13013e002c3f784b512a2068434489db041a087c4478cff01e603bc04782550232342c29782591cee18244c7819106da341c001882b059107761188a9d000e05a41ee81d5921a2a7c5228a950bf2289c3f788bb12a224240d0869f0d3a276c52c8a5f135e087c24a854f0ece240449682c4831f1d9444e418984561d9444741859bca27e20b4ca9d07a62a62091cd350ee20ce4165411f850a0d3a001ca95000619d40c7410b89f22a4a041c5590ca9019636a871102d10166085831a800f2a7400383db1531013e4e589b5130100ae54a875d1181001e54c899b153a019454a802b000e013c0cc8a39121a1e640fc86bf0e121bec35e86bb0d6a01644ab837906f60d8c1be87b70d0e1adc44e82691396273c4db82730a961d7424a88fb095a) (ReplayFast.packedGroup 6 0x19c433b8aaa85c7162454d42018052075454f832106de0dc44d28e9b06f60de44228c41024214ac04f800b09962a4c2d18c2b06a60bcc6868609007e15343ae84db1c86094425a8e830616389473b82151b8e0e1465887411a12117c3088a990ab615e466182171bba0b8c315811d0f3e0804139826509e22a6a171cc41024214ac04f800b0b460d4c1798d0d0c12342422f86111d8a20cc1348a0b085e24dc42986211bd237f4316838b1bca373c15487370d0617843748a9b14720b8a1c2ca99005200fc0ea8a9f06420dec1bc884509962a4c1b88a3f134a292c2fb8385042a0a541e08534870b18542fc875d042e172c2b686650f3e210413283850a1e29741ee437183aa2a7c190836f007e17e41bc837b09962a4c422854d0eba136c3518957135e2a640b4857e8643085454c868c83ab075443a8a9a83ab29944a88813144e2a6a054c957075100fe10a858a80532a741e0855d0b2a2a7405185290142132454f8e4306160dc405485910eba3104090852b013e002c74d89571c4a094473b82150b4a371c1908cff1a1618240148615131216ac2da816908962a642ad83db094e14341ff86111bba18ac54d8e1308ca0e0c25986330b5217fc01f81d48b570a5454c4029814602842648a9f14ca153426f84cb0052024437a8a9b0d1621d447f432181460284264895706422a6a2d2ca9d0b2a028c29480a109922a7c2a68a650aee21d454d455d8b4a15342ca8a9d0a5202a42c88a990eba136c1b88957042a0a542da81690ab9169654e83c08b2b153429489570152164454e8a930b2a0dbc3ae84db0b4a05a42ae45a58b2a2a642bf42019d8a156c7218e77132e384c49b846510a637a46fe89911c5619142ff864704022a6a169ca5d05a515fe2bf8a9c8b3f2a4c3ae854d0f4116562a68a93153e29942b88a9a8b2308542c5458f90ee284a2c5ca95153215e22c4ca9312221cdc35c84f90f6228e4351891911720f0432545798af22a72283ca450a0d15fe14a84fe8af30f6c14a81448ae70a5444640a98a9a02745498a9d015214a405384c9153e299454d857190ea20022aec7a10aab1a8c0ed425384a616941654345868a2aa2230c461153d14a62948a98889726ec2f7844a8a53085434645138d460b2c2c841d592a23b0c28981d4888f21dc223449d90d62a6a238c5150eb21474499816d09390c2e54c830b042a1a32185ca9d06160dbc4ab837906f6132c2388a930a9a24cc54e87590be205a454c829509fd0c2e54f8a6506162a7a238ca9d0152029c2648a9f14ca0c2a1e2c75d00b10eee1be8a9a86cf28e42a9892b09d1098622a899684a30eec128836315390946128869b153d024e04686548053024c014826086cb04641e24251842a0eec54e836506ce132c549825106c62a7c5328529070a2a542388a988a530eec1b189570422082429481190082072c1908a9a84a32a741b18a9f14ca09421ddc3bb15320a5454e43bb842a0eea2a0c857153914f60b4846e817f0dbc05f45378c2e277229ac3db0b6911c614a84708a530f042b88119107111e60b1847911ae09a207fc43f01fd1186213846085370a6c1f7451f8dc2055436c4257953a0ee412b419193ae0642128c41b08322a6c43a82508a1b2a5425586630729013628688cd118900ce05180330099147628a89330eb2152c2c9421b8ece1d5c10d40bf878202fa209ca950826143452685f90ede1d5413486a30f4a26ca05fc295017d146e526825483ab24dc0ea40af878200f40574513932e28a421a413b827609a2282ca9f06c610fc306442184562212169c91f1466273c39f85b082e31084169415982e2056436d44f7806a17a2276c5331266113a202c37b080a0de421f874310ea289c4ab88f486130c2466b809f055632c45728cd8869b0d3454d408381060aa220ec0fd08390fee40183fa885b200c216444592a61112148c29115390e16298838486030c0454f4145828a2a72086c761021913964f2858e88ab1d6449341b3930a2a6a037c31903660284037441f883e2a721a7c34f153507ae37e81ea81370a8404d42f388aa0bca15ac2b5114d007600e80190ddd138e011801f0ddd137e01e868e899b1a8c13487a502d512de4f287ac81a71bdc06944a78a562a741798455199a330c1ed81448947288c497449f945e28cc55541a5834a2a4a24ec7b304d109461288a9e8937046c2ec81d08277177c3e641398d2228a42ca40cd827604e4066449787822072249c1fd1531123e54f8a65061722041858b670fb10fae51383ea874f2a741bd83a689130a5454c447f802e004418b842b064911f654e83c30751115650e8575114d11261bc837b080a294207ac10101ea03f448344458f1e1ef221aca9f0d1229141e7442f94a6265a216c3fb0b75018e71c8062884702641b04037806e099a1b0c58106c1107e1ed82950f890eb64ea83ac85f314fc2a782f915250d361a68966846708cc0e8441d8bea084a204c235097a071c08a84a48747116c4e883a288032a7421f891c85e714ac54a8cc5199a0bca1ffcd071a421dc21feca9309f224441d243fb86b614ac6668a1d1a12149452982a887d72a7c532887508110f8624989d30c810f763d6889e876f0edc2da40838a52020a174ca9905d22bf417743bd833a1f5a1d9ca450a121b921d1c90f0f150aa61ad852b199a))))) (q (q (q (ReplayFast.packedGroup 6 0x107a020c3cb07a22aa2012c215004a1a3201fc9650ca1009613f8a9f004a2a4c05180a109922a72012ca9d004a05a410a829511190096225827f153e2a741bc837b099630ac1ad852b108a31042d1835305e625940148a950eba390c74d8957007e0c2c12882150a9a0094394871514ba23944778041005209fc54f8a9d06f20dec01288ef11ca23c452e87150e521c9422584cb18560d6c29588451882168c1a982f312ca24b449c8a950eba255c01f8349042208242a68a9b0d6201241fe857b1131012667f899700922a543ae85f9042e226450980c1027e26b40298005020a0a0410382e904ca084c20d82fb097a126a024cd130bf222640608651027e26b4029800501260a0417482fa80832a6c49689390d62010427c83fd026e21a42bd8367072a06b411e82690f5a1e5c46b83548083330c184800b1a1a1824684845f1bba2a547628e771c4a265c49b8e130572220c0768de908ca1f044c88e2b029e191416685ff030e191c1bf8e3b09c212cc33482d6804b112c13f8a9f153a0de41bd84cb108a3104014892d1272255c01f8251042208242a68049004a2a6c48880410e6e1d1c27c83fd10d20d9a020c911152a1d7402086150a1a1abc136832309d2106c08d863d067a072a020c9110b4630ac6618a9519620aa42fc8cd719b204fc4d786710ac228fc24f8aab071e1fc2012c44b19860c24005827f153e2a741bc837b099630ac1ad852b108a31042d1835305e6343430489651a12117c2a682110616094401f8a9503d224dc15c80291bba24b449c8e431d363b144ab84b51d0639dc7128209110603b46f487c10c5a1e0454d82cd122205f4169841b14720d64274811b039601dc02083e3099200940a083c080932a741e1844b19860c2413f8a9f06f20dec2658c2b06b614ac4228c410b460d4c1798d0d12ca342422f854d0422094401f8a9503d224dc0148ddd125a24e44ab8349041208542ad82950b6a0f5c0a68215061600a401f827f153e112c54e837906f6132c1e182950b6a2a5410485f900922a6a0a6c14d035637f46f488531b8e274c4e787eb15362a7c41f8a950a7632c448b85a30eba30ac661858906b220a4154861d0bea0f641438779062226b402982f704c106ae014827f153e2a741bc837b108a37742ad844b19860c2400584cb18560d6c2958c410b460d4c1798d0d0c122594684845f0a9a094454a81e9126e0ae4315814d0786085414a85b50eba255c104862d1536244415281ab04fe0854128830b1c4a00fc7628e9b1c8639dc00e84e3137e18cc2ff864706fe38ec7158e13132106ae15882a90e421c4c30f8a3909f213cc3508451026e1a8c0d583c888a31cb4376861d085d098614082e883571bdc4ac414d8896330c184800b04fe2a7c54e837906f6132c615835b0a56211462085a306a60bcc686860912ca342422f854d152a07a449b82b9110603b42ad802904fe2a7c54e837906f621146ee844b19860c242658c2b06b614ac62085a306a60bcc68689651a12117c2a6830b04a200fc54a81e9126e220c6f48dfd052a0f0c49689390eba390c74d8ec512ae12d47418e77069238941048215029a373c3168dc713a6245c40289cb139e1fac29d883f04c214ec48b8e431cee1c4c30e85c7129a1eb470a84e10355098654d8359105217d41ec85cb135a26bc02988a10502293c25741e9932e098454d8273147213c427c861f122203640f482648563168c22a82a8854b2a543ae8cb10c6e18fc30a83950af61142024c68b078624b449c8a9512ae0d242a6813f135a26bc1408a4f0092132413582950eba255c1a4854d03b626bc1408a4f0092132401382ef05f60ac4152869704062102152c6ed000e13dc41e8498827f2a543ae89bb1372248c15286b10d4612ac09f4203840620a2225c2150af10d6654983591246061a1c7c7330e7e2aaa0bec2510f3226042a980290a9a132c549817d125a24e4491427f80f22a6a0dfc94f153905f6549891f0f321ac40c381bf04d100fe10a803f153a0a541e9846e807f0c2c13f802906920e3c024803f1539049e08e8113024e05f454a40ed8c3637746f44085868e021413e847e81d70d6c297407d81da01f407542bd8a2a0af2217c0d9000d0f760be865c81630294058832e870b333450e437386b614cc616437192ae0dbc0b5432182d211ba0aac15502da113a171c07709890b0e4ec8a92854b2a4c26c8458850708fc1248aa8843f254c301420183421a6c10f41d582d222320d4cd1f1a69051e2f685dc81671d8c152403f95320dcc4328581004e0b0a014ca9d007e075454f832106f60de442284cb0b3e0e1454c81d5153e0c841bd8379108a132c100836f06e200fc2a6825112ae00a41858e25042a082462081210a56027c54985a318560d4c1798d0d0e82342422f8cb11496269451f8e9b001618242ad8579198637742258833141610bc49b82b90c560b8c3ae84db105609a44198ddd1986156c5258a3f0d46168c7218c411d8a33fc1548e1311062a6c2328de905a6051c6e8852d1a261b5c22783dd0b42272c33581a905061ca43f380b28897156c090852b013e2a4c2d18c2b06a60bcc6868d0908be32c400586091c863b1473b820b08ce38d417189971c2624dc54d82b905a618ac23286330bfe191c1bf8e3b1c5626446fe8de911060aa41c5ccd719b2) (ReplayFast.packedGroup 6 0x6461dc8190855b0f5c156441f8496149207ec0fd15251076150802e84bf1e6c54e425b8496097a0d1c1a304b50f461e88a988497087c12542f385e6287220cc4650c71031608b80c487f72a7454d849287671ba41d943f589c207a43348482861b34a437c8d268047008c010830c8037006400d830c828b2a7414a814487db169c2c943eb953e290c2d643e994b60cb213fc27f1c3105160a28a9c855b10e415642df94320b7a1e8c20507a10b866e782e087cb284452d414587b60512170c2d705c10ec650383b0874f0d2402983a6870f117474d838686af009469e410185320c2207ec0fd02020d5a1ecc875143d0f561b789f487a3277c2ad432d890224ea0d6c5571c4a38a2091ccd719b20c440d686ee820f048c67f83fe80a3014c0284103820603f43568106864f0c9c580832c8797254c4bd43699ba20da21e4ca45085106763ac88c280e3029c0ce80708777156c54c417d843e05f465843b781ce0b9a17dccc305f50b861708ddd1bc90ec6538877e844708ac11143a784f60ba21d2ca950eba18542b640d5952608b406a439f953e06640c0438f95360364261421f843e28744c788e701d50e2632b86ef140d0946522825086e7296c49d82a506db120419e43679882168c404435b8efa281a044c49701122032028c05109410d66029807a81cb232c33480e480572a5430f802a86af1fec39d851886ab00941114353953a254454f843f06a6255c2378353153a254454f835506320a641d3435592a22a7c213895705390d4e54e83d315310cf66898a0686132a741e083a88243048450e898f11ce281217dc04b199a263c0be8cb11409070e1258a11196215d40e1404f8c0e013a179c04b06a50b866ff899085bf37fc4c942db9bfe18b2076c88301d90b5e4418dea859b214c07642b59a6624da152cd330b750a2e1848d0a80170c24005409f813e342a144c09f1a19098604f800a84bf0a24300424f85121942125c2891a11087e1ad854684370d6c29541218242151a104c3c302d20ec20e2c2cd153902e605c82a4835711e454d408387f6020a083c107083906a60d58a9c834f15cc54e41818a462a7a019c297006505ee2dc820882e7093c549409381262a7a0a7c50f0d32150a09cc7d110fe1112055c951086901f65338578809f18240274069846211a2027c14f1269012e090852a808f2a6402780470556027c02580ab009e011c155809f001601a467f8d0b0c12184409c809f19fe342c03e8a9c82732a7c34d825f153502ae6208121056a02ac686861107fe33fc0918139153a0a5420084c906f20dec03981a682730aac04f8c4102420ad405586111a1a0ffc67f8683153e097c54d41239a2615640d4407d84b22a546618ccd024624946898d1e80d3013c0348a9f14ca29144a8813880d32a640258069052a2a72034ca9d08020264264404f808e0aac04f8d3d06da02ac0c082b502421fe462040479532011c14a8a9c808f32c454c80470a56027c0058069009e2a640348a9d03fa2a6a027ca9502fa3434304861100fa0ffc6898cff0bce1a0c6588a950eae18540128a9b153a2a7c54a8cb1087e221c0f384f107da07542fc804f0b961ab42f182a50c6e087a0a5c09f0157002c686860880fb343468f877080d3011c295809f001632c454c8d3d06da06043048d0b1a1a33fc0be8a9d032608c43e587b90886107c54f89570a0d011e118803d15320484620809d153a0f040348a9902f62a7c54e83730242310404e835b185a32c40238a6510b5011e54a824b008d01a60e283091986092c02883db068e01f414580ab071a05d40b980690295011e54c812118822a54028834700fa011a0bdca9d06e60484620809d06b630b41188cb1009215fc2008947087e2a540b4895706f205ec1fa821b0c2a17e428688990b9615f431a86370c5e2a6c274891107121a8a0e2cd3d06da02740c0824707a9012e14b804b05be012c295809f00160a5c1358d3d046200cc43e802d152a330c0298c410eba33342a582f31a1a182430883ff08be33fc684877104c2347c6898193038a2a543ae86150bce2a7c27f85f902d212820e2ccb10a5e122c2f28cd719b20c44616818d0f522a744198545101a071408d82d70c3a1ca416d807f153a15fc11d842b05c20b741eb8a2485b72a7c1f4895110c50b5e39b868308aa0b6c53482d7153d0b7e1b6852b013e002c3048d0d114e00cc0be42d7877620ea025c1211882012c3078a9c8303344c005860b0c12156467f8d0a82ff28540bf8181146d0b361e085b4826b2a541ec85f50b9604d439c42b1873e0e84256425384a6116a10fca39043d070e3be8a94836f06dc0e184e8854b09942ea8536850f2a7421f846e84ff26746ee865884db08ac26e410b953e10640854261926602ca12fc95107d5096e1bd89aa84a3102c2c3424f8f5e134211ec9d306ad08560b08443023d084603b8073074904c6098812d0729082612e825b049e097c29c880683d338cc46a8e348363377454c862b0ab506b60c6833283570f341db41879536001c37b84be80fb0d6c615812100fa31020bdc35b1856048462081870c9205ea0c3c35b18560484620809d036210fc15b417d952a330c2ba8384829f0ffc515414d8bd205044088958827f275c16f410590d62a6a060c44111fd024e2068b0b07c9012654e85791616)) (q (ReplayFast.packedGroup 6 0x74403d81cd023612ac03b83d50d46130c10584e90c5215b201cca9d15320a5454989110a6623a454a87630bf2032423e88e100f612ac25883230d461ab42778447097e083c1a886c512d2096a01aca93122214cc01388e9038610ac54a85f9080e1b7c4ab83830f0a00e42fb84530c2a0c8c35182690f9e2cd440a84b10b7a1e4406c86c5006900e654a8a93004e070c215840d082e2a742308e8315320a5466183671856168c620817d04360a242ba844f1bba384c0a584b51cee389469e82c31456011415c80ed07a211947128313047e092472181a9146e0cf201ac6cb0629009e54e8a930a660f0454c8295072e009c01c831910f2284c1848957099200d40c385d08073009c0e18a99072e2a4c2158911080e10343bc84170071061e1358a9d052a2a543b185f9152600940ea829b05ee014c44c87a90c3a1ca436a82030aa900e64ab8a95021a2a7414a8a930a6600940ea8223049207942bf81a9044e09e41a1832505020b740ed829b137226ec49184c909b2065a013ca9d0782070c54c83971d060a54615821b1526168c620817d051232c41258e131222330c1b38a95029612d473b8e251a7a0c4c49e822b1456078c15c81a303620d2443c83171c86009c01a84f70ba2061c022846908ca04743a58e330ef60c7418f803905dd0d26615821b1526168c620817d051232c41258d3d14562a740e18a99072e052c15c81b106260794124823f052a37747418e130856330c25a8e771c4a10343bc8329082e390c0d48283066628dc198836b0dde10b408e41c3953a12240e184030611070e5498a9d09122a5403c81d5062629143b185f90a662a641ad890905020c941a484db0f4220ba031ce250cb6070c714845106fe25ac176844b02c20e1c74987771c26018a0c4c247005a06221cbca9d052a0f4c1b78396848b09141898499153111a61e88ddc88c72a741b78e831532156c54985a3096a39dc69e8e4303090ff654a81d506e615b43b389c286e7289c31286230c52256c3e642c3952a178c54987450a662a7454d89111472256c1fe82c311d21a8c1b9895706fa0c8c26c878513a2273431385ef0c2609fc38084b686e72a742448400867b1d2c08e41e1953621cc0f087a6865b25ac17641b5952613e448887630a6617e45228469001206d44d78a5909b624b44344187953a0a5454984f9038a28e40c3418599862a547128c2b18820d9c02283d108ca17fc326843502c210a4176896b06fe1d2c22283730309002e145800a831306240128420861f1dfc152c3e5065a0cf4152408d8046006c04640639c4a118c031877b0eda19e4377830e891724c427243b18e9611147198e350ef638a446f8545076227e210ac37f0e9611141b98214873b2a6c51c872f073911762488a94875f166c1d74351952614cc1a842db88ba248416d44738716236c41943dd87ba12821b4c59d13e509fe26a8b1b0add03961cc866f01c908561b4827f1c5104761bf83770c9a10d408e821485870b0c549446b908211ca172c9fd153509060fc8241056904764b582ed0851011667f8044821f043c08e82e488733a5421c444b9d2a11aa176ce9505d90b5e6e882d6886b3a6c21a44419d361102097c12f08950b6e16d844a88cb1194225445f825e18ca22ec2db0c71092e125845e889f284422f41c39432386a0b2c76702ca113a020c041153901160e1804486bf064c24542b396160aca1adc43f06bd00fe1ad803e838705f40e1442d885a117219cc339153511ce239826486bf0dbc1af4443953628e443986c6862b1fec2b242f399ae33641888314816712c4059417d85e605f21cdc79108150d7e14a839a849f110c1af412b825630ac5498c410b46093a239c5f308e5115e54f84570b0d05ee0bd8aaa88af2d9c22b435f86be1c3a161c4f905850ece1258d1a864b07940f38324836b17e452281b507660baa253c06b079d02ae54f8a2901550ece34485f90ec60eca113c283044e2aa20b9ccd90ee6190c05e4043808605ca0bbca4f02ed12661158498893703645094499804a1b3a014c0290d9d04364f2810c810729c43b4808289271be43ba448b84560c2c2c1448392661c2a0cbc211032d114e54985310e76256a117c84508a50896112822e846707b41194479905624ea227c0530b990fa63d5816a875f142c227430f861e196a17bca950cea27da117c22f05ed0e266ee894a86cf30ac1b38a92861b0c3454d437399fe1dec3b6830d07110db667f817d1a0e330c54a8cb101d60dca186c30d1122203a19cc9c704d10ad60fc836d056904ae1d78cc302562a52106c1f9067207e415a87690a8a281a095c12b041a195a041ccff19862a54538820d01050ebe3b486568083131c02083ae84b71e142de404586e611e41f4804504b511fe115821888f30cb41b9cd131a3624ec120837282fb086c0be446992a2119e5168689148a0f621fdc0d104290ace1bc837b09960aca1dec3fb153a10fc54c8033052a1c1426480a107790b96499886b05c90afe15f826887db14241f6445d87a21d2a22cce29077627e2179c77d05e51156411864e88a338b471e444b9c5618ea222ce2b1c79098613086088017002c30444419d86149a21ccec30bf9034676180d0886b3b1429344299d8a03421a5c07706950f564ab83d4818b042406240e5918e0392128c251153d) (q (ReplayFast.packedGroup 6 0x16454c8a9d052a067c54e843f004e2a6c4358a93122213e40ea80ff00e2010c29f813680b3009c54d886b1526244454a853315322a4c54e8489033e10fc01381d500d60164038ca9d087e2a4c54d84f9004e10043e38957073901ae1158355062501663b3805880c71d9c50b40519376051a021c2390e6e223a01cca9f004e254434483ea804f2a6c01c8027153e254443a8079109a1fbc43681a1007708ac4474039804e2a6401c8a9f12a200ec54d4039953a2a4c0138a9f00722a544a88a99052a2a6c51380430a66244443a88e9148a17e43b1884d0fde21b452f8a59049e01ac23b89af0ada18940d24043804e2a7c54d8a27152600e454a895115320e0c299891111d20dcc3c285f9109a11744368169034d00e60138a9f15362a6401c8951007721344368578805b25ac22a802c80732a6c7098a950ec617e40138a9f148a2a4c2d18c411856086c0be82891962092c1ba8a9d15320a547128e43122221d425a8951144e01e4055884d00722a6c0138a9f10ea2a4c4888533153a08ac3b185f9148a2a6414a8951109a1e244368a5f14b2080436887c703aa07940f38369079226bc4178281136e26d41f682e5130d00e669e8cff06da21b46898a2b009e03b43e381d5034e1a3474180030dee0e040b18e7705d600e417b8dc7058209b201cc2e108ca17fc326844102c20344176821512d500d63c88818805b0bb421c83fa801329040044027953a10fc013402b9c4a252c4ef84650bfe193421a811f08520bb44b5837f0e9611143bd876d1c521bbc18789f8804f2a7401383630a822a742444027833e2a6c0138a9d15320a54015883703fa09f4148822e80572a542fc802d15322a4c4888a9d006a14fc2fb873b0eae1854015803b008600e40b4856f00f6172c1348051063221e403180c912ae0f54264820b0f3e09ac26184ef08d5018e2fb802b04d21e5c35185f91526244440a84bf040e06ac27d84ef12121ab4525812d086229743e44051805a2a5401a87570bf2185401c81690b96199c2fb802b152614fc39d803b0ade09a40138a9900a2010c351807900c6255c3bc8a9d15320f5c0b48347052a2a4c48880c91076056c20b8281040e0bbc06c8871044a07dc243824304c603dc2b54063953a233c0bb838280872a741a9836f027e0324191403b95261234425856a807315fc54c4035804e03fc54e402d953215e454e80271532010c1bd8035005a0c5a01ac039004e010c54c8a9d07a605a401a80ff152a1d5c2fc80791526244401d861f0c3a10bc06c8a9d06f2255c07f8a93005a00940c48721010e02f40bb82a680772a7401380ff0072010c54c8169152a1d5c2fc83c1068e0a5402885cb13e200ec016822b099222840388266807700ec0c585d080872a6434640398afe2a6201ac027153a03fc54a875715320f0401a85f9152614fc488803902d21d540998a9d01fe00b40128713099208440434039953215fa01aca9d052a0ea2015ca930a7e244427a80fd108605bc1c74027804e15e454c402795362a7401a8a99052a009c015804302d20712015ca93004e163c01a8453152a2a7454c8295122214cc47485f90192238423e802b0d5a0c8a013c0391c26390c18c80351532156c6ee8a931856168c620817d04360a2401381071a262a540a584b51cee2a7469e8a2b057206c4031895706de100c2648e8304d6061427884430171018e54e8a99052a2472021c4530bee2a4c488853311d22a542fc802b0936010a01fc20905d500e654980350072114c299891111d22a5430a8a9d15320a543b185f9032e075434684c900560e941ea895704e200fa021c957152a18542fc8a9d00560e941ea803f8f3e11aa01cca9d007211846158a930b4631040be821b0512009c0838d3d145600d40a582b9036214cc54a85f90ec6244454c82951bba23a468981d50d1a01ec4ab84ab09620bac1ea8a4f081a384c20d846303c213c405c4039952600d42998911153a2a6414a88e912a2289c1c183fc806b00e454e8027006a0dbc54c82950ab63a0c6898c2b18822a4c2d1817d04360a240838a950bf207540158ddd1c8601e46158c411526168c65883b319860d9c54a821b02fa052c25a8e771c4a2a74709804319fe00fc1068083057203b41e88465023a1d2c2228e331c6a1dec1868e2911be15144fc852d1401010e549844304e613c41324039804e00d454c8c2b1526168c620817d04360a240838d13029634f451582b9007230ac54985a3188205f410d8289004e041c0a58d3d14560ae454e80351c8608ac1b78e8312ae0f046588d1312222a542fc8cc30a6612d473b8e25148a289c43a83f9091216d40ea8003001206d44d786f7054e33fc54c836d011626dc4da89bb039604ac2ad80ed101e24fc16b8ddd08be28042ff82df0c9a018c16088050ffa273c2e8889309ae20ba01cc57f00061bdc6ee81b1153a390c1158d3d06de3a0c4ab8c2b18822a4c2d18cb107660f044888533096a39dc7128e1308c613e451c85590f6e148449d83d108ca04743a58e330ef612cc0a6859d008500d654e84891239009e54a8763153a009c54c80350632061c01c84c9152a17e40cb4039804e00d443c8038832f2a7414a802503aa0d641f74187806a21e40138a93122214cc47482c300720fdc4ab8a9d15320a5454a87630bf20c4c11581d503b2) (ReplayFast.packedGroup 6 0x20941674083953e010c1bc837b07e62944424884100e609ac42f406199b2335c0c68311002e138c00e82490656048c141405d953e10fc0cf8a4f0456106c206883d032e15dc126892d093d015e3be8a950aea08ac1b28295007a010c54d8773003a017419f834100ae01743be8a950aea0f040b08295149e2a6c1888cd919ae19c40c686770ee6008400282f50876018420d8a2714662a7c0cf843f081a0754035840f107a1d9c1bc8a5101060aec003857e8107104440580b501060f5c27f4083907a0d0419f8913149e2a5441283e7092623cc52585f90ace0c5c261810702a21c84371406185ea0d0419f891307820a540418a9f033e10fc03580610f320aec0b1857f10f2000c3bc828280c3104440586f7014a058c43588790ef2005c19740578dde181413a8075034a2a7c0cf843f06b6066c0ea806b01a6106c0308057109207ec526855505e60a040788326810721d43c6808280bb1df454a857507820a541158365007a0a345278a9b19b2335c02e8021015e10ec0d5877d152a15d40b08a4f052a01741e0803d05ea0b3c13784cb153602bc3cc8cd919ae008421d8005062206340cf823b087e10843b3868108021014058877d152a15d40b08a5109962a6c1158799052a0a1401e8a4f083628cc206883d035a01dc03985c506c220b406b8053049a065c0a941ad99ae033417c84f50aee171412680d68163058c435887901621de400b41ab953e254451388750d2a1e3206bc14b08e501763be8a950aea08ac1b28161007a010c54d86ef0c0a01d40d28a9f087e066c069819f0836103402e80d711da132a0d2c951144e034a0cdc957080104fe4a8802714862a74549822b087e0d6c07f8a6d031604fc3b38482830f17e43b185090db500264f28008830b067c54f81a1148a115a04ac881153d01ee1ed843f052211bc1bc889c802f0d0c1a240158c2a0862008c933095614542cc4001802200540008a9f09921002000c017002a21b40c38b6303362994436807b03260c4c0f281e7148a161411889c1152a06140c88a5f14b20004504840b0d9a1b4425885970b1a2a6449687ff04a60254467846e8337291454d8011002a1e242648400830f2a4c01381dd0f8e22341bc816915360246532822b148625445b1886d0f1206841898191111e1d9c50b407b90da2a6c5138231000229140cd895706f202441e781a1081608040c381a5153617e4258888d03aa000c0b3807a834b2a5454c807c833721b400b801503b9063e2418568801b003400a818e832f153c2a582188323153c39582188317153c2a582188313384c54d874b061a0ec20c3c7670eb220c20c2c7670eba20c2014c22d00521e1a0bbc44d05fa2a62084c861021105be39287028257127c49683ec821329341ef833681a7154c1c983c3051902de3b3875d0439019e3b3871d043900b60848112801f2a6454f800f02de0f02007c3c1008633fc1ed8cc305160f4c25a8a9f12a22a547418afd02d22a6c0cd817710ea390c69e8a27001e004c116802d153e0f4c4a883db152a2bf40b48a9b0086066c0bb8875144e08b43fc8009148a22ec3f787630bf2129c43686c314b21b4446783a91062153c4dd89b5136e019c0ec812b03a6164c17180b70fee034a016cd13148a22ec2fc84a710da1b0c52f8a59119e223c418888b0a9e31043b38e7705f60ffc02784851bba28ac0d8802d121a1e3435182af012d00b654a8dc702c2156c4a5807b005a12ac23c877e82fb2a7c34d8a4510ea299422b4177953e2a6c43a81770d362a7a0bbca9f14ca291422b416f852a254454d8a2710ea05bc52283ab0ac505be0078013087e0c0a0b0c3c109bd056e26f8298829b1854142414b91a2234c41940fd846a00f41e084df0bd203f42e841478ece1d5c1104117887e0ada089ca9b004e21ac54989110226045c19c40ab804e29344308703152614c40a38933015602cc35186ad07d2210201cc039153102ae0138a930eba120a01cc0ab009200e20a3c027152614c41e2413f899a009a04bc09708b504de54a84ab13521c62099ca9d06f6134a08fca63091503b60b0886d023d031671280ec80a308a44e2404380a203143488a65153a2a6414a8a9b0086119c4ab84008257169c15f40c580a22a640558a9d087e0222016ce1313be00b454d4089953a1124346408388221bdc0b1402d85b627e4041802d0aae29ba02cc43f10dd014654f805102d215fc54c405180b204ac54e8051007a0f04118808909ba2a7c062895706c62a6c0a0811b06fa2a6454a82730eba2a6c51c85f909e2085c17b80d904ca1e443db826904ea1bec2608162818b2a7421f868d1531014654c8a9d052a2a7c21f81d5153a04ac54c8a9b052a178c39a8059152a185451c8a9f153a10fc3ab80c500a21d54134837d0f2e06441d4412f952a1d5c2fc8a4d15320a5434681d512ae24240dd851a825704ac54e412d86321a4a091c331024504ae54f812b06f20dec265843f127904ae54c8a9f087e1a32083c84f0c1d03f614c855e81f312ac03d40f782361fca076ce1305c21dfc709844508b102f650282a4817321b40d08725056d025e4968512811703e404b4087952a1d4c21940839c4a0b7c097802d06fe111470989fa805b2a742ff802c80e325140d6845080b30ef40554043953e21d418d4039808600e454d4043952a)))) (q (q (ReplayFast.packedGroup 6 0xf042fc869712aa03dc2d9402b9bba384c0658a9919620aac54e802b06ae00141c280e3140a31040138099153a026c2648295080100ae0658a99153632c4155803919fe027c1308a9d126a0b340158049129632c41558a9d004e389401c8cff0ab602444ef80850e960314689830d12760324242402b988203cc50283bb096a3a0c0788e77007233fc721802a81c710fc0cf8223000a252c0138039046a389467f83e50776277c3a581891c6638d44cf8d13067610ac02180510492078c26381a300c6107401885e901c5018e18b806281972a646618048816b0d5c21f8420815306fc58583ac808f009c02382cd1c4a0dac1ad84b51d06156c72180a90e96277c1c4401784f607bc0f8838d03da07cc013823b079a0f5c00b88f3064e032c05a4093847a024c4ab853c81e70bec0fe4085804e021421140f180e62a72038c071153503b608c814c81d303a41db401983320062071ce25137e1d2a06bc2e10831008e14b887c8037008c00d840881a71194490841881a333fc1204025804a2a6203dce831cee12d403d40b191aa19a405840c9998600141c240bf87ca07e205dca71000a281a05cc03d03e607b44798825078e0b1a05ac33f06b9024611a811110190226264830880f71934196808880272a740cf807a801b004c00640898122022422040b191be2364134867311aa237425440af8326089a01ac03d006902a654e8015023900463b18010814b066c01b4029832600a2028c19300a1024e13f8a9480c7067c031402f854200ba027c04f036101166618a9510120112048c0ed01a20054214408b948a2a7a004c009153d01f603e8a9e805700540154089802a10d2041c015073d01fe00a810a80f300540494075802a0602039c0150a0901be2518a9e80db00541804067802a1de2031c0150329017e00a883a80b7005421e4059802a1b9a01fc875153d00de4a88a9e806700cc1d14015802a2a7201ac293105900ce12e8276802b00540248a98802b00dc21f819f045600cc00a806680672a4c0138a9900b6254414a818b06b601ac01d81d500c5005654d8037152a00540138033141e1c0a00ac015052a2a6200ac43f002a0d8c1dc83a8802b01e402c806d144e25441c18037152a17e41838a45087e1d8c01a801501460284264803f064203e201fc951007e04ea01ac7630bf2289c43a8a4502b200d40c3854902be1e442e140358ec617e45138a450a3e061c0ac850902be05b42cb852109620e6a00ac43f152a067c1168015006e051c513895107062a543c28395060e11d428684b10d4600d4132403780da00dc4a8802711022a4c0cf843f00de0c2c54c807300be01fc01d807480ff0a540ea872e80eb009c4998a930a66063c3b3831280e7067c21f8245152901be0cf843f08fe00dc0138933152614cc53285711535010e050812c8073010c01c406d86b62a62034ca930dba009a01bca99006e10fc0444067806e10fc0cf8117089202840b081dc806f00dc54d405b8d362a5421f802710c20d6c097403794ca289c522869b12a20f62019c933152614cc1c840219536232427e401f846a133c01b40198032007c01081c6800f052c06b88d70715001602d8a9d000a05842ba877d152900160028a9f000e2a74532803305321df4003805b153a001454f8a6510da2a542ba8075078202e40348795038a1f1c054876702d229142fc817301f500ce02d800710da004c006400580b6001c436819f0066004c0508073013201bc18c84b900da003403385170e4a1a943be86ef000a001c394805b153a21b4116819f0322138c66b8a95153217e44198295071a05540ea83a707b900ce02d8a9d000e21b40cf8a99052a01fc264837906f6183c019889d00a61ca40ea889880ff2a7414a800710da247203ac05b0782137c00380a10996056c000405f9536289c44d405b953a001c4368a99052a016c4ab891c80b7001c66c8cd7024e1df454a8a990ee6016c02f819f13fe28344d1813e80bf009c4368a9d052a075454987c701222a6a02dc027149a1df454a85f9000e21b454e8a99052a07543b98a9f017e044c17540079536016c0038a9c80b72a4c25d802680af105c20a8016800f001c54c401d807a0c4466c8cd7031a138c17988250abe01d40f8807f0666022a003ca9b000e067c54f88750309001e00e8a9b00b610fc3be8a950aea08ac0cb829500ae1d6c3b9803d06ca066c06982690c0a09ec17a868105e2001c37b816280af016c21f877d152a15d4115877319b2335c33b86711536015c05f805f032e0a540ea819b02c201ac3b380c906f22944030ca2f146617e4086812b05d5017e21f809b01321324064405b9536015c280401d953603cc02b877d152a010c1158cd710ea21ac5ae8873107a2a7c02d85f900be1df454a8a9f085617e4035876700ae2a6c1888cd919ae06343b9801d0042001421d851f00c2105c41d80830926061a030c06b0ece2a7c215851f02b209ec2128779002e05c419882ff064e145c36d81eb02be020c09484e70dee0f0401e82950149017e377860500de26e4346895706f60fcc467858100be04f42da405b952a2a7c3bc806b0ece0c4466c8cd7031a138c14e809312ae0de41bd841714a2005c03085f900b6008413d80ad087602ec28b851f05d21b6c391805301c60cd202dc6ef0c0a016c4dc881a814b) (q (ReplayFast.packedGroup 6 0x2a74486886b01ea020c00b4019833210fc123806a802f000c09c8108802b2a7414a80c108f5004e54e82950801002e1af81d50825001e04c80328007005454e8a990026000c01380850121000e00d8a99153a17e400a8a9b000621b4041842b03320154013800700b21b7c1bd889d14ba298c0058e331c6a1dec270876d002e046c08a826700ba20444bd82950782006200bc007002d006637b87ba8017009c001886d153a2a6402a80150332001c02c837b113a005c0098115153200540cc800310da001c033805b082e007c54e805906f6009c0058a9b08561b7c041801b02361e6449f83c3000a31047098cb11c4a013c1ab894300d6010c0318051005e040c0f282490b0206a42da826b06521f942174017804e00e40098235002a06643e1800310da2a7454c805500b20dec44e805b0bf210ac012872900d6010c0318051005e07942c081a90062015c056887d0292099c0c18164801700540018a9d1532004c0138cb110da002c14a83c1003a0f5c0e2400b9b8e00e467f82ab013e310409083ff10da020c73b8e130092330c50283e5056a011a003c03919fe004c65882ab013e310409083ff003e2a74001886d002a020c73b8e131536066454c8055004e08d47128e43107a0c640038a9d00260c6401383f70122000c54e8a9910da160418440078032017c1bd84c914a216040188a5d14c6002c001886d1532004c01c80150332007c54e8055004e017c1bd8a510b0206a45318a5d099200c411a8e131536020c6588e25121a018400f8a9d0072005454d80271532004c0cc800310da020c2fc801b0ec6015402f837b0b0213240188075145e08d40cb890d14a2298c52e80191c2610ac6588e250236045400b81cd00ee130c0a7800700ba013c1ab8943016a1ca4416802f020607940b28267059202c413d898680eb2a6c3cc890d007208d441081630396046c49f88b9078602a4351814302d20f6c17b4061894a072c119814103b201dc1df82ad016a130c51b8007009d002e6e380fd04760f0402481c5050a1a2c0a18cc300160f5c00b817f140a0dac0e685ff00ee031c061807b098630b462a837f000e0aa420f874b056a0b82027cddd007233fc155809f02420ffc73b8e431456013c1b585ff00f60dfc3a583d1054a28140248cc280bb1e6471981e907ea203c40886f1046d005e01c8013022a046c6ee8003003e2a7454c8cb1024217e44368015010639dc7098a9b19fe0aac04f8e251c8607640fa81df016a013c02e803919fe0aac04f812107fe28ac70983d10092071400b8cc30dde02f202ec0d30bfe01ec1bf874b1c6638d41fa880f102216f200dc015000621b4009802712ae016418c801a80ab0a7c0004015803e2a74009800310da067c54c806b002a1ca4392875714c629742fc802704760a5404884ff014a075401e8497009200040d483d704aa172c250808f147e19c433b8053155620b413c831900ce2aa200ac01315322a74001886d004e067c14a809100022942009c763000621b454e8a99004e004c49e80a1014613243464013953a000c013861510da004c54c829503aa04cc00081c9002a010c01a8053051d005600187251536007c54e8a99052a21b40ea80a50c2a298c52e8b33033e01d400982550bf2117451f8087002a199431b843109d224b41f6809680670a54436809b011100ae436893d02660004265401395362a7454c8295004e07f4009401f953a0dbc54c83d3052a0a1a00dca9d01220402001c003153a10fc013893d1532028c159868c8007000c54e8a99087e11ec14a4003953203c4001801b0eae185454d8a9d087e17e414a801f002a04342a58a9d087e17dc30a85f90eae075405284370b96085c274863101b226dc01940158c5e005200fc43f03aa18dc2e5401b953a07f454d400b9bba00e467f8cc30516002c01383ff009e18441ab82cd0c5602340fc84851a2637cc6f8843f033e00e4210801b00a2092420a8417060900560ea845c800703c473b8e43000617fc54c8027153a0a5400a80990136132420040159c262a6c00f8a9d188203cc14a855b078200e4013823b1962389467f846506d6277c7198e350ef61db44cf830d06761bbc00a8cc3019228146ee820507ca02ec1528d1306ae10fc21081a9049202ba00fc03919fe32c4155809f153a310407983ff0ab609840248ddd01920ae4315401582ea007a001ce4300060dfc078807a80072a740138a991536000c06480d104b23102001c027005600f454e83c11b8e2a6454d8799019600e411a8cb101e2389467f854b021a377400a861f0c3a05340a1828d129a036402a87eb092a15dc471850f0b1e053c496841b146628bc1a58c2d112e0e2c709821f01d638d43a583d1033e0a940e78357016a07642bf80cd0576000a00ac54b0056371c54c80c5002a05a42bf40158eae17e46e38a990092172c3aa8027153a024401e83c1052a2a6c3cc80550fd61cb420080a504da1fcc0eb83790cee24fc0e48061002a0172062c027153a031454d8049052a253410b816909fd034654e803919fe32c4155809f01e60ffc51580b502ae125a064c03919fe32c4155809f153a330c0648cc30072009c04c8a9d0136132467f8cb10556027c11a8005033e10fc492838500be344c1ff848503f2349c0de880c819331040798a0507fe034400283e4818b) (ReplayFast.packedGroup 5 0x2a6401988fe800f2a7421f893d016e000c00b8a9d087e067c1118249047e002c01e823b000e0dbc092806d0082077419f8178800f002c54e843f127a00f405b8a99052a1a342bf813306f2001c345868102f20b5401a4007953a10fc001893300522a6414a81d5014a1cbc43588ff0e5204dc1cc84c3000e043c13440178a2a2a6414a835b03aa029452685f9021e1cbc23886da8017000c4358a9d087e067c1118039127a00541e0803d016e24cc48884bb09121c94394840109fe097c4ab816902ce03bc005872f0826005c26d8a9904d20e640bb81a90042130c163841b00ee0cfc05c81cc8027006c54c8a9d087e24f40018a9300222a7421f85f9000629343b1851515262a6c016810500d2244425d858f021e051435187250672004c372895706e207040dc87ab0262084a00dca990036028454985a3185600e41ab8049008a029c62040118b3a004200dca990036037c54c8a9d033e10fc035401b86ae00e4620801b152630ac2d180490089006e54e80a309920a542004015802a10fc54e40159532005414a8a9c802b000c24e87c7153624340018933002a08ac0cf8a9d014a0754189803b0e5e1d9c0cb8577120200ac3f38a93005a020200bc933075d005654d890d000621ac1a780170a96006c549802d05a6047c09c80151266000a00ac4ad11fe1fac3f387d30fda019400e8669118e130c27780150d5a06da00ec0e5089a19cc337817a8037005c001834f121a21ac08f801b0cbe19943318661073206cc2618a33093e23f415887e70b7e0574226401b803600f41368a9c8037000c08f8017069e2434435866d0cea19c42b083990366130c51983a105621f9c226815d09d5005e00189330006243443584ad0fda1f4400d800310d6243425687d10fd6005c54e83c1153200f400e80ed0c3a1b54146855104e223fc060803314ba298c38f89770a22140c16584e8803b000c54c886b0092243425687d1003a15443ab85f30b9605a42bf401d800621ac4868a9900922a7414a80c10eba00740018a9910d6243447f8a9d018212b43f38049052a1d741ca84ab000e113416c81c4803b0e5426184ab07320b640e2401b952600b429f839100ca006a00ac00310d62a7448680c115320a541b1853d149a095c00a811f095a1f4c024834f0f320b2435685f5119e04d44da89710e9e0d3200dc00310d62a7448680c1095a1f9c54c8049052a1d741ca84ab089a0b640e24017953a000c54c8295121a21ac0fe8615002e24cc0014017895a1f9c00d875d0a9607fc21f850d002e024c22683990986001e003846c80372a4c1f1853f09de1cec1f085d70591005e54e843f0006))) (q (ReplayFast.packedGroup 4 0x2a6400288cf012a094443681a6800b009c5498533002200b435140039532000c0248a9480072a6c002842715322a741e9800b0036152c3ae8295000624cc0098007000a000c00d8a99153a0f4c1b7800b0a960a5449982c500a60b4421f8058800f1c0c2fc82c50a3a067428a8a4d021e02cc42080530db61e44168847107e201fc03c81af08360f2a002c00b0036152c54e8a99052a000c4358933000a001c215843f0616010c01e8133057a018a003c19d0166005a002c00b0036005454c855b007233fc620804b013e09846e3801905f60ffc3088cc306ce02ac6ee84810c5600e467f800b1882012c04f83ff000a02fc003401b953a005454c82950ab600e467f800b1882012c04f82611b8e006417d83ff0c2234f451582cd000e0dbc1e982868033012454c400780062a6c70985571bba001a005ca9b00162a4c00184bb15322a7400180ff003205ba003c007002a371c06b8e43000e00546e3877f13f20b84038837f06ee2a74039807a80172a7407f800b1535005e3818861149a210435687ab02d601343514013800606840cc87028017027454e843f033e152c01e82230016039c06d8a990d1a008c06a84c8800f2a74003854f0a9610fc49e40078036004c54d8a9d087e067c111803d000624cc435800b000e036c06780d50d16) (q (ReplayFast.packedGroup 3 0xda002c005054601a454d40058006001442e8a9a800b000c54c8005152a009c04a8037076a01f42b14005800a08ac0054005800600dc01383b5153a17e454c8005119e24cc549853300120a0400380e9016500260018037004e0ed454e85f91532001446780091526025428a89b31036278407484ed00de158c43681a68017000c013848f002200dc1da8a9d0bf22a6400288cf00122a4c04a85150442004c0018037004e0ed454e85f9153200144678933152614cc1408007001602ca009c9b31036278400584ed00de158c43681a68023009c0d081930e05002e06e80e105cd001e00180270f5600dc1da8a9d0bf2) (ReplayFast.packedGroup 2 0xa9d000e00040088a9a800300040d0800915350006002800310da0034005829900022272005c00f000900260048013001500260048a9a80072a6c001817c801f000c00740138006022a008c0031099002e00187888013000c01f40078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008004000008000008000000000000000049020000820240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008004000008000008000000000000000049020000820240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008004000008000008000000000000000049020000820240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 53, 59, 77, 84, 87, 90, 159, 183, 206, 219, 229, 231, 234] 0x4a008004000008000008000000000000000049020000820240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
