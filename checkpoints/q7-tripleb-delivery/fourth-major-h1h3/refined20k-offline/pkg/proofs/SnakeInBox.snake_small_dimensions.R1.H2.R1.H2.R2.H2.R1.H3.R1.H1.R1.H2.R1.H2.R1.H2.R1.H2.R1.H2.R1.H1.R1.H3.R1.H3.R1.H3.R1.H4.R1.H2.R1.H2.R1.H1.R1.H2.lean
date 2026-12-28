import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x17a2b4558a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2cc52835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x109159) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c728c9)) (.fork (leaf 0x110197) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x130830))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021e43b839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x85)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c631461883)) (.fork (leaf 0xd619c31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1b435863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21c434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10315d) (leaf 0x1be36c678cb)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1662ac51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1942a845)) (.fork (leaf 0x10f1b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18e31461883)) (.fork (leaf 0xe619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a29451825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639471863)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2344580d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1a233c668cb)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba15426845)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x87)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d452835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x10e1c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394718c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346584d)) (.fork (leaf 0xf61b435863) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a804)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10e1ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d459835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a26c4681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746689d)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb155b2b4)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43683d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181fb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4d897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x10f195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133836))) (.fork (.fork (leaf 0xba15429815) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b23544c859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10e1d1)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1ba36c668cb)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda19426845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10c177) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4561234)) (leaf 0x37c3f8600bf1742d84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc588af) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b454831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x17a2744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x252c589441587a223c4207c91504bd0fde3318af687df0c5c12b43ed95fa14941f5c08f04750fa636f89a90d790f9e3a28bbd0e7d0f961fd8415153a0f62083c105020e096a1f1cb6f0f210f7e54f8a9109dd0f664108a1113990f5e57e824516aa09021e8cb0111da07e447843c5870a0e0c12b43c186d20dbc12d43bf9f4a3ed2180c3011c090ec61808e02873f0c04700439b860237fa1ccc3011bf90a7e14f8d1a872f0a7c68c4395853e345a1c9c29f1a290e4614f8d12859f0b3c686438f859e342a1c6c2cf1a110e2e1678d0687130b3c68242d585aa33ba1b1c2d519d90d8616a8cea86bf0b54674435d85aa339a1adc00b19bd0d5e16c8c8686ab0b64642434f85b2320a1a6c2d919010ce61658c6485a30b4462a433185a2314a169c2d3188d0b6e1698c44855730dc16d82ab18510cbe16d8c2482932bbc0a4432d927e2f644a1432b955a210c4ff43258626121a190c97512790c6e3a28ba30e850c3636c874286171d1c364871286131a5c34c8b12860f207c50889ce860b207c508885a80bb017412b430384ca17942ec43019bf200046fd42bf95fa0afc37187a885eb01e403742f395f61c4c5cc871085db317462f80878bde021c58042d599c609a467242cf9a021b9468142cd99e22d3c67942af9a3a347c0c0c1810dfe2bea14fcd0f04da344214ecccf199a32845a38ca284f332dc072400b8016332465b829500160b5c16c8cc904f231dc6438c9900160b641658cc904f2332c6578cb11942328c64a8c8505da31d214acc8b168a323213cccb718da2cec637400b85e60a7416c8c8905ae31ec16a8c6b05a2316c1678295053e0abc166827900163ecc7d88bea8017002c5fc427984f2301a166c2cd18210abe1578c1e853f0a7c6174295852a30fa167c2cf18990a7616c82d705960b441698c9d193e32346438c7718f231bc6338c55188e0bd4155829d184e30a46118c1701da305217acc37186619c2179c2d905ae0b2c6598cb51942328c1708c99190e31e4176cc6518ba2cd462f42e1994632846458b4119190b6e16d8c1304c6305216dc29d182d0b6663e826b18fd0b5e16582d518d10b2e16b82d905960aac14e8c39187630cc6138c291846305c0738c1485b30b4c62442d785a2315a16ac2d505a60b3c62542d585a23162169cc410006310a168cc4f04ca3142167c295059630f214ac29f052a30b214fc2af053e3072157c2cd055e303a166c2cd059e3ec47d78be8859f002c5fb42cd84f23012165c295055630aa14ac29f052a306a14fc2af053e3032157c2af05963ebc7d68be68597002c5fa42af84f2300a155c295053a306214ac29f052a302a14fc29f05563eb47d58be48557002c5f9429f84f2300214ec29518120a7414f8fa91f4e2f8214fc00b17dd0a7613c8bfc852b0a5414e8fab1f522f8a14ec00b17e10a565ff827995e62fea005caef17d900260048b97001509de0048b95001509d60048b93001509ce0048b91001509be0048b850015001e0048b73001500160028b23000d09b60028b21000d09ae0028b1f000d000e0028b1d000d00060008b1b000509a60008b19000509960008b170005098e0008b150005097e57a8af1161d096e5798aef161909665788af51615095e5778af316110956571800a84732b84005423795b6002a119cad7001508c656a800a8433264c0054215931e002a109c859000d083642b800684172154003420590a6001a0fcc851000d07d6427800683e3213400341e79096001a0e9c849000d07264238006838f202c00141bd900e000a0dcc805000506de3fe800a836b1bdc00341b18dea001a0d6c6f3000d06ae3768006834f1bac003419b8dd2001a0cac6e7000d062635c8002830b1adc00141758d66000a0b7c6b1000505b6312800682d7188c00341698c3e001a0b3c61d000d059630d800682c71864003415f8c2e001a0aec615000d052e3098006828f175c001413f8baa000a09ac5d3000504be2e88002825b173c001412b8b96001a094c5c9000d049e2e380068237171400341198b86001a08bc5c1000d04562df8006822316f4003410f8b76001a081c5b9000d04062c4800281ff161c00140fd8b0a000a07dc583000503e62bf800281db15f400140e78af6000a071c0070af20012069c0070aee0012068c0070aea0012066c0070ae60012065c0070ae20012063c0070ade0012062c0030ada000205fc0030ad6000205cc0030ad20002057c0030ace0002054c0030aca0002053c0030ac60002052c55b0011028e2ac8008814314d4004409f8a62002204ec4cf0011026e263800881330fac004409787d20022048c30900090226183800480ff0c14002407586060012039c301000901b616d800080d70b5c000406985aa0002033c2d300010196165800880c7059c002406182ca001202fc16300090176097800080b704b40004059824e000202bc0a900090156052800480a7028c0024051813e0012027c09d0009013604d8004809702640024043812e001201ac061000900be02f80048053016c002402780b20012012c0570009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x36846d18d9516e23632375ce69117639aa374c7a715f91b9e57b80d7167a0352368c95712a20c4c19f46c5868e2c9c1a146bb85de0e8a31dcb05081611f625a835a88af2a245418b1286b712145be847c86ab105c4a143399226243c58940df95ee037c59380da85c32bfc0bf828f05050b6657e860708ad0ae657f82b915fa1faa16bcaff052e157a13ecaff052e09f416ac1ef03da095a167c6070cf10b36371873a859705fc2af429f95f60304150819c84f30edc48b8b00828b098c2c540c1828a1b4457d400b859a1aec14f82cf05a233fc16a83550672002c16582d705b2337c6668ce119160b8413c8c8d1916333c6668c5d18be030431d8af684f3319463c8279191a333c637866484f3321c63a8c85193632bc13c8cc486730ce464a835b053a32aa1aac35b053a0d546578cc70016338235dc2af1a510b3669e8d3b0d7634ac1668d2c8d770b4467d838f072e0d8e1578d2685a30d8c35d834f198e0b441aa8cb08d7733741a78cc1196e336c6678b4919990d3e1688cad19560b84169c2ab19210b461558339192d0aae1a786bb0d8a0b4416985b705551b161768c628d771a9463945b7986216dc61946b99bd6001c6f646b79c4a001471346b59c6621ac71a46b39dd625ec77444a989523d2c51b8f4c89532bec7a584a91e991ac67bb85071ee91abe7ca82771f2d0d5e7ce80091f3d0d5619c8c9b06ae1a9416b8c7686730d5435782ed06711abe3528c7485db31741768af7010a317a157c2af15fd1ab670b88451c3108ee11d8afc8d570964433893c8d4b31b43048c6e8d33097c135825a8d2f208447a46718b321c52336c6d90e81198e0f881c91391197e45e865e8cc3179c3c8465f9186097a0fac20d03ea2732315c62b0b22162a32ac669084d194e37286090f4a08ea328c6110c9718a431582588c4b1cfc30f812b04bd188e4e78bcd13a118860b1816b0cf5187e39d819b0e7d18761c0837704b5186e3f286dd0e75186657e81530b8509161228afc864b2c14259832489db13b4583461795f605fc24e819e8c2b1c3c57d461383022bfa283ca8f0a0e2c1a0bacb07134629d40ba89cc8c2319f40ae860f8d12097a2e9c2470492093412d83730ba62c42306ca8b133229ea305c843121517e6582849d02f611fa2f9c66115ed17c659b82208bdf092409e82228baf041c12d803701c11756286824d043d174e2468375068d08de0e7806e843308640db82371625174605a80b704ad173e209841104ad172e580882312a22a2c2e245c9960223c45e688f282bb19f40ae86788b8f0f041a045c591da2c022a5c90b0a9624022e1c2490485170611d824100be16fe125825a8b7b020c06b45bb8d4e1aa458945b99426283c5068a1104be1a843518b128b2b3cbc50a8f308b27249c495825e8b13087459882208b0f2c142428b7f08fd161657f82bb02e609fa2c1cafd09ca137411d45818eca1d84589457f90c609622beca1f14322c4a2bdc6df04b115e63a18b9f0e8115de491891f04bd147e4c0851e8aeb355c6b645739b42093c6d145718df611322b7c90b175624122b6cb05080e12cc2a9456b91ea2c022b4c12f02ea0962233c3fb08cd11b64218a4b08d9159e4858bad1211159657d87470df61afc38845639086292c5054561908209622afc27d15fd156e5018bd1140d156636186bc8a3f1fb428f45578aae2c122a2c8cd0a89155e23e8b890901154e23e8b048aa33d7c1398f6088f71f7c23d854f15fd14ce4ad85328a9f2da413e454d82ba097a2a5c16308e1152642089fe8a8f217c4a245458d1a265a2a1c843155a24022a0c25f103a23d229fc979088914f67458ea08a773bd41378ef68a633e042984539970613ba29bc7b115f914d61fd84e88a6718b442f8944898f131c7c54531898e3e22294ca0f141a2c4a290c62d0cb9115637d86df08a9147e5638ae48a330fd426f45118a2219fa28bcaff04fe2d9c13d4511973e1a02265caad0995142e4c585b5097d140e31485d889eb1b2c12f44eb8bb6096226fcb070a4a119a269caad088a11640b4825e89a32bec3a386bf0e29133e3a4874d16251336529847c8997210c48044c992422c4a263cf8504ea3e1a262c8631022203a261c6e313fd130657e8457156211643d681a704bd12fe33c8baf0cf512f63ba877304b112e6318865a895f217c23044a395fe079413d44a195fe1f7c0ec827c89371cec5e0873c892f22d445b8b1288f72bfc3ef844a88f32bec3868bc10e1511de5518aab162511ce41e88a488cf2c1c0e8846688e3084c12f446d914e2f54452446b90462a2c4e5446984fe2bfa20ac4151601119e28084ee88cb10b4195427b84f62bfa231c7750c621762230c975128d117e13a853c850b0a1457f440187f6100422ec32b160d116e1f98482862b0c54188825687df0c641f744599202079c483445795fa2ac43d3445584d21dbc36086bc88a72c1c3b78a9114e511463ad8761081d113e57f829103b20a02226c6df0e75112e0e5828488932104480444592122f4c483443b955a240221cc6fb07d110de5628a8914722b7221acb0715062a8421744338fa61f6c589443191522f44456442f94ea2c1a216c9a713520962215c8b91166097a214caad160d109e32f8af6884b101c29284e6884725ac4bb8b128843149c55f8afc881f2444207441792a6) (ReplayFast.packedGroup 6 0x232c1bb8698871f1d440df86f28593178413287710c06140a0a6c2c9029902561f0809482c314b40b042ab85560e3a176c2ab197a0bb43368cd486bb0aac1ae8551197d1ac63f786b0895312a43f9482d8fde1fca415cf2d1e7520a67958f3a904b3c2c78e48139e163c6a408ced90761203e75a8eca901b3adc764480b9d6a3b22404ce8b1d45201e7328e7a900b399c73d48039cce39f2400c3951ca10c066e483008fff372c18047fd9b3e36ca3fdcd9d1b651fe66cf8db48fef35d46c3400b801635921cbc00b1ac50e3e65e835c85570e3c1558c92871f323c65443579f1a0d5a1b1cf8d1f2502ce0598d4c865f02cc6a5400b8166002c6a742d1865e34d2059c7f706c60e5c1c780b305a233f23fbc32f1a711fd61978d3686af3e441ab44c79f06131a358cf730d611fce7b886b08e4b3dbc39247f19eda1c92254cf4909511fbe7a384a88c573d1431546b39e8618aa2dbcf410b6d0ec677383b0873f3b941cf453b9dc614ec3598eee8a7714ec77d47eb9d4e1fa674987e79d021f5673686ef9cae1ade3568e42872b38541ca43939c260e4a1c6ce1107191ad6706838a8d5b0e6435a86b71c161ab470d46b78d6e38a235ac6b51c6d0c066ed830086bf37641af434d9bae0d3235ccdd306610e663e783990d7237443778de08d731ae46f747cf9b761f066d287bf9b1e1abe6bc86a59ad619c66aa83919a820e261578d2e86bb334c17642af8cda0abc1c8838919ea33441ae42af855e3482336ccbb0aa3323c65242db98460b6a1dfcc2105b50d5e1df83570d5e3e6a1abc3571f450efe1df85510d5e3e622a8c3571f4112a62a88f5d09523d4a2a8c5511ecd18ae3158f5b09523d42315c5511ec916de2db8f5909523d3a2dbc5511ec50ec61d886b31de50ec629d8efe873f0e7c3598ef0873f14ec77e439b87361acc776439b8a763be21cac39507361ab4711439b8d6e38c21cac6b51c7d0e4e1c983950d5a38821cac6b71c5d0e4e35a8e3c871b0e341c986ad1c3d0e4e35b8e2c871b1ad471d438b87160e343568e1c871b1adc715438b8d6a38e2180c30107161bbc6f4438b8d7237da1afc3b106be1bbc6f3435f8d7237d21a6c39f069a1bbc6f2434d8d7237ca198c39b06621bbc6f143318d7237c2197c32f072a02cc67c838c865f0abc69242ed85da0e4c1c5835f19ed0bb61578d2285b70d3435282ed06620b6c19785b68b43168401e8af68b833d545268f568a4f3b7c76e85271dba0f3476f452792ae2c02243c5270c1512062e08afc80bb2c1457f8481090e064402e423784ca023c11b413184d2061c0aa81308c1b0004433883f101d177e57f817f05ad0f561e58b0107aa23c22ecc2650bbe17622f8c7470cd901be132807700dd17be57d874b0ce1170e13280ad011e01ba09ec249027a17c42f745bb84c618aa2acc2690ab116e63068b0682a32bf40a885c28a3f283450785bb0b710026004851e898b000426247bb84ca140a200c3f30801118e132846286170c2c57d42bf856a0afa161c2b90585112e57f829108950c16002830487d309a41f4443984d210e2212c425160d0d6e1ad8b048cbb2bdc32e8ba707ed0a0649f8bb3128d068657f855f16b60a020cfcafb033e2d2c0d0445593521152055c26b015513be2778b0689cf139c58344f189e22c1a3d7c7af15f91eae3d58afc8f5b1eb457e47a98f522bf2003c00710051c5638a8afa87470e8c58047b58002203a139c27314b909d613a8ac28f63001442d455584ee155206dc0db15ed196e32d8af68cb3196457b47a78cba2bda313c26b0c4d1e964798b008f4723bc580415b8dca2bcc0ad40938c122bcc04942dd80020b723d0c8f11601173600185cc8f3b09bc4cb479b84d204c21d0c3a116010e961d28b00874f0e9c58043ab87562c021f8c26f07e10ea61d48b008df309b437c479984ca01ba06ac0d515ed035e06b8af681b3036457b40dd81ba2bda3cac26300550c3e002830e8f27067c57d41a383462bea242c485160911fe23f8b048907120c582478f89022c1235ec2690d7908fe11f8afc8483090457e423d847a2bf2121c24315f91e362438b048e231c4457d470b8e162bea389c71315f51c363868afa8f1709dc56e477994ea2c1a3bbca79160d1d965388b068ec729ec583472194ee2c1a2aeca73160d13a62748b0686c30a0457f428385062bfa13fc27f15fd0d3e13285d885a700242ae40b386c202cc66b8cd9199e333414e82d30166335c6668ccf0d1d0b4e57b810d196e32f465382d3052b322c31c8c8c81671c841a78cb7052a0d3c65b87630e4202cc1698ca9191e0d3435282ed06620b6c2db832f18422ca46114763869e32dc3908af71946329c05982d2852b3284653829505a502ce64580b319191d860e582b5050d15de75c85771d7506760ce8afa863f0c7418f82568eb7210c21d4759927a2f5c4a147539aa21d3c6a9473987fe095a2c5c26310c216cc2c5430d8e8e0c32399c3e70c3e1d2c12f4729924a24a458945b78b6e30d21a7c34f19811ac63588f7a8e4b1ac47bc4721869e330a176c2ed18c11a963528c70806b00e401a83408ba7092c124825b05d6174c1a3470f843e2d4411146ff9cd20dc473546f79b421ef46d146f59d72245c75d4075867e01d41a046f38eae070c12f86f1800a096a377cddf05723772376cdaf1b62))) (q (q (ReplayFast.packedGroup 6 0xe5c12c4adb95fe062c56cc2b305052b5e410825e95ab2bfc15a80b106c12b4e16d83bf07121d4c2ba4ad1893a05fc567c47f17161e3a566c82f12890db657f829702fe0a121b5c36b06da2c42565c083010a1712564caf701b22cc406e45a38b4616340a2466395f61c443a5866304bd16f657b803b079616f2561c2b305092b0628081d90b112aae3d48bc30dd10e5e545881b1395002e1df8397158234fc55f8aab00152b06197800a957f06ec6954ab59e02267c78143bf99e2030467942db956a0b6c2d083be956b2bec1df803f05b52aae16880b28f4b1e945804aa18c6a18041a749c795fe02c415d89c6953f05fc54ac4b30911227631b85af11392a4e3a98d2c8b0b2bfc0588584951f18dc2d781449513333c0868ccc8d271a4c5034a878c6a18dc12c46639506198c2a589c8950707e40e4890a9503082c0e9890a81db0444093867a81cf03b40738678903b19fc08786788b372bdc344859b103a29ee5d287a694f31a2c3468b12903b207457b4a778bda171253acba70ad529ce12f85ab0c2129c634385fb0cfd29964218a0a94c72bfc0c582bb0a2d297e57d8a330d9e11e24b4c2fd05b90f361e6896916012976019879494b704a408d865894b3181c25f4a578e8e1b6439e469383e227fa348c6930d222c4a52acaff052e05fc2344a53960a05fc24ac49508fd293e3a386d70635291e4cc877894832934454408b955a28e2038c08b00e1264657f82b31321262e3a3825e82c724044c5890b02c6097a51fc7490e7d28f655882ed8c0e2402155cda10f86368a14ec2ab053a0bb251dce491cb91d7e6a8875f1aa5009606d802501ad06ee6a881bb1aa526de4db8afc9473103c2b78445107617f412f4a298c060962513c9150bfa241a512cf131e451f163e2825e944720ec12f44cd859a1b8c2664a219aa21d5c6a94a1d9aee35fa50dc50109e5285e6d087c51b45164e75c85931d751e860b1814b0f41278e0b681670f41276e2b581690b89276619c890a83c707840f1825693af07540eb8256938f2bfc14b817308d127166a887511aa526de2ff890702da1eb24dac90b02c6240235fc6bf0d791336088874284671d1c3a2873d0c2613320dbc1b704662c4a08ecccf199a0474090825a935f1af412c49a584be103c41b890c932f3ac4762407180e21e624cace0705e238224c9caff057626460c5827a931f12cc3c642ff85fe0b724c6c117020619ea4c5c8371216082c4574987930e103c4834989856a128a4c3cbad0bfe24aa4c0c70d02321c4a4becbb50c2925ee7938f3684f309e412d496f905a1acc26387f106c614c41ab45858b0a2bfa4b6c6cf0e15161614b858492c71ee412f495f829624aa4a6c6fb0dfa09624a4cd7f1b29215642a8b04926f2c1425a88f0926b16d42364929930a24a2499c00104b124ae207825f106e242a494c6070b6a19e2493c5e1069d249657f827b16ae0d822c7c58f028906d60da81ab0f5d248e3418bab0cf915065808415081e17ac2a0481d8b361a242f947a5881e097c40e87a4923f2c140bf8905960a12542c349038d0e17f433f48fb960e076447cc50509d123be4778b0491eb180c1a748f395ee17b43ec865a91e32c140c5855291df062c25d8552891712b4245878c851b2bfc14682ad06c123b657e86e30c0e2ae437448eb8252046c3d345e795ee1a1c2f3842690ff216443f48e9893a2bec3678a3713a1216e42d8afc904f29343c742f1904e0bc458048e5929e257429448df949a12ec45248dd893a00ec19f48d7847e2d4c12048d5949a1e3a3ddca4d09662292092c8211391048e09281231621195657b85e30caa1eea466c5fb0d0e1a12464ca4b059923160bd825691872bdc28f88590b32197245ecb130a5228b44e748b5948a1d3439f48b382ba19f40948858915b0acc1434625914a22a40e98624913b165c0a248938572182433c4171826e05c43cd489186822ddc1a248899602208c3f9488595ee17a434384269107097c2158839115d21fe4e989d1103e1b3412f487793a208144e548619336267412c485b8bf61ee429b8bbf0f59215e4cd885690b32844509825e8bb317d42ec4087810e2bda42bc81b0c19215623f8b5d0f191ce61fe87388b7b2bdc15085bc90a70b8c16e4851960e14140ef84ec83d307ac0f48256909f05543cd484d85de129419f484b910622244e5484995f60a8409b819c908f26844d18258906b2684418c83d0f6920be4ab83cd16011fce58089510b8910de2498b0507e60c9213bc95904ee1f6c21b448389260c4c24147ef9e223c921cdcf051dc20e6a3f5cebd1d9d1fa674a8eae8fcf3a5475447d59cde3a0a3e7c3311cb11f067228e588d73391472f46b58d721ad23dfcda71b791bce6d38dc28ddf140c6c846b79af63642357cd7b1b2d0e461c88d6c855f0abc6a446ad9a623522352c2af1a851a666988d428ce319c43f58ebe8ce319b43f48eaa8cdb19b43f38e968cdb0e643ea8e8487330e2c3778e7087170cc435b8e5a866319b4198838b0732383a336c6ad1c8d0cc62a883310f9e37522a8c5450f8236fa2a2c52d0f7e36a2296c5030d5e364a281c5030d4a35f2281c3910ce235ba1c8c389072235621c4c2af0712351217ac26500260f1417a42af86ba0abc699402b801e00341318049062a00aa1f0c96304de15121bbc3811182) (ReplayFast.packedGroup 6 0x2c5c412439f962e3c621cac39f1d7a3b4a1c9c393132a0e5472947df8726393a29dc3931c990e7e29d8b1885533b5c1cf42a5854a2bec15487df15ed06e60dc88349643032c5f74b098bca23d24d3c4111801120e2418b04898b269c41d84c495a31274590489d8dfa2272523c0cb161125a65688b0491d3291c58345bb892623a217ac00d05e9103618e89688623103418845978b5e16ea2c5c5970b152e465c88afe8bef1dac2ee85f7069d10de21b8b048303076c0c0827a8d5b1fd435644638bc618142314c1f92aa18b44a14c1d85720ad4555caab15f9306e37286e3048a306615a8afc982f2ab43b14c15951621da609c09b16213046204840b04ad303e4c58aee981b12b425b8bf098172c1c2e784e895e712f45794c098b9e0b72603ca8b160d3016423877898072c1c5568a4698032c1c4cf8bff955a10ba5fecb0507de2fee249847e92d310244b44bf99daa0e7a5fbc5b50e752fd612c81c712152fce253855497e30a4c1448b108c4b16cc3124bef90b21b344e646c78d8e1af2501ca111076280a5f6c74b0e812fae093810f0e892fa636986be97cf07645a8c291043d10163b68b5081bb037459f80d48807100c202825697cb0a3c10f4be392aa250a5f0c0bb017a095a293c52710250dfe7208e4886f70dec1bf8b1097bf0e241c88575037634fa5dbcbb70dea2c025ebc25700ce25e45eacb67067d2f461e28b0112f22f3e4aa8942979b010c026821e97932bdc03e80de91af3b04046cb191da214ea02bc02100322bf42df808d11ad014e0298057043d01460288055043d2f0e57b8427173217ca4c5c74b131506c60d8825e976f3ae41de8eba976b25d43ac478b95321e2a1bfce6906fe39aa1bdce6b06f639a25c0ce69170239aa3f5c7eb073515fe432857e976725fc2da88a88f5b25fc33c47ab8f5a2eec3d54ba38c6217843b58ba2976305e40be82568e1b2bec2cf87df0e192ebe57e8d8b0dee29d66ca8daa88c32bdc6518a7486430c845d88460975b251c5d8893c94ef2a4453b4ba994ee2c022dfc2490b7d2e9e36589ca974b1d1c36b8742974718141a7431187060b8c1888968972f2a3456e4b958322003418c803116f52e4e018833e8ddb36c43768d8b1b292e461418b3f04f52e3e42c8a06970f25e43ac4b8595ee1f645ba45b9955a16e25c1c0bd0f292dfe171834896f7095c2e8879496f316cc5bbc6fd0b220512155c2ab142e097a2c5c6fd0b152dd657b895b0b3e1e9a5b9c82f12b60cf22ddc6fd0b751f366d087cd1b452dbe57d82970f25174e1a18b750681171e24985c6805f124c2e94029805200bc06a46bb905e255435d8b0096db0f1c588403580ea00d412d4b67905e250a5afcb171e2d2d7657d817b16912d6e5ba83a696af17a412f44838976120a3f9c083010a1fca5aac60912012d4e4ba890096a32ac453e4b4f949a12cc5568a08969b28245de8a02810f2a2c4cc8b4a810b02140434b4995f612745a445d3912200dc2e94b4b939a2edc4e94b49807606725a3c0370b8f0c4c2e34b458276086a0d3c1a70e81024603f80910d892d0642087b48d570c844ba88690d552cf64ba846c96732bf41218b39047d2cee09b82a104352cd61e588dc965300dc1e58b289667292c195460b92ea182a598c03704b52cbe12c842d1082218c3da4b2d93322ab453e4a3f9caa39cc73a86eb1c821f0247ac63511e9036606b805101b1070e3f18a3e837f35446a981bf0386096a307c6870c1d2ca61778493067d01860ce80610f252c9e33e8ba90d01018e10d8063043d2c961748346964716d433e410b8212042c5884b2195f61b3c51b870c963f28dc189878e8a6b2c1c27f8534963b0ae415a867e956b2bec0a1803302fa0672428cb07156a104c42885ce956b2c1c28284ef09e207741e24851878a214253ac29d06ba2a2465b433d867a2df41a2496f8a0a0e8a408cb0114ea1e8a2e0c5c112dd1ac62e086b08a4f149c408439b956a149c1cd45b78b8216da29dc5270a751fd61df87f48d6b265435a4331877e265416d83311cbd0e364ca838c8a8b0efc16d85451b850e4e4ca839290032654400432f877e0cba168c3bf05a10abe16d83bf055d02ce1df80b28cdb0b6c4ca83bf0cda3aa21c5c3bf132a0b6c1c547cf85b60efc4ca87ce8ddf0efc16d86ee8a5b0efc16d852c87330b6c1df899507323a0a352c2db077e1a922a8c3bf05b6154258dc2db077e15146de4391877e0b6c1c84389877e0b6c1c4435d877e0b6c1ae429d877e0b6c14e4503877e0b6c2818d968fef002c3fb482d8b8220b2254c5c1095118ae2e0862a8d6717043594825956a2092409cab510250e7e293839e8763149c76d83b096332ad47834b17956a3c220abc1570f352c5657f82b50895068e31a893c804f067401381a2961f05641214b0d831e064412b4b0b8ae636ba584c0cd0b521842576cafb0bde16643a58aec8f9b1f443e6825e9607097c42c883914092be657d829702fe067257aca4d0aa52bce5578a479516291a578c07f04b52bbe57d871515db2edc30a43779cd20ddc735418d960a12ec0c6855295d700c406b4a7792aa29da574c5b514962292573c2b90fca0902572cda104c2368a571c36f006e0d12570cb01010614541d041a195fe0a440d0468f999e1a3c6664adf81821b3c1114add933221644e84397908e)) (q (ReplayFast.packedGroup 6 0x18747354c87869a36ac6e044e589ca157a63fcc7f0ec932164aa8c8494ef29dc5804c858bda23da641c7510e790d3658b834c8d6b2c5c35a435f962e0d7a3ffcb170ffd0c0658b830087172c5c1c547cf962e1f3a1cccb17073131fe5e2876298fb29fc53c4c7b8a0e1d8a63cc493160929062598a4098ef2bfc159827a98e72bfc0ec8291145513ee27d855498db0a3c456453392fe14ca4b2caf712ca167c32d4c67960e2a443bc45578976155a61ec143051e275c03d821a943b36bc37686f714392fb628a821a97af141c546821a8b5b16b45f64421884214945004bb5893e124c3114b9d960a12740bf847e959b2bfc56d8b3f1321189643486248ecf35443b38d5294d320dc4888566919739a44658e6a8e2715cc6d5463f893e124c4e441b1930206c4389463d8c7e18f4577492992521f924afc4fd0aa9239e43485b311491ece4ff8bdb14011e962d688cb114d1b4e4bc846a8cc71f9437187b28c372a2c5964583960a263c5ac856c8ab331c4388446b950e0964432894487d31c545ce87128657033406987a480cf0e0c580806b00da00044ba8c7300ce2bdc4aa862d17c625145378869065625342f188f486570cac5808af70bc623d2195c2590d860fa2033c06712ea180c3ad406795fe0e0c58084e5065625d4036806b18e6319c3c68a4d08fe184c03380b1052231da119c95118b5019e036806b0f1a2934195847f0c260e0c5808c79000231cc4ba84dd09ca16d40e18067145a28c42c18c7d0c362bf44d18c7f0e961b7c2ac8a691901019e19585b5160a01b4035878d149a11fc0bf861318f20004033838318e625d4119846b0d961d1c3888741007a1b4c12c858b10d22b3461e446b8b6a070c4ba8b0118fa1b0c63d8943176a254c4a5803d0e221d2c3a6840f18da11dc4af890684670cac2da8b0500da01ac3c68a4d08fe05fc309838316022a2c63c800100ce31cc4ba84dd09ca08cc36587470e221d0401e81ab176a29b4311423398fa268c361861b08d6272c57e88e704661b0c5458a6f14ce169c51386631256194c08b851091cf0cac036806b0f1a29342da801700220e0c639847f0c26070c63c8975160200545eb8943007a239c388874b0e9a31b2640ca27125531fe2da89750e7e1d0461a87ed0ca60ce44838aa314ce0d522c1c5b5038625d43a3861f0e820ae43f287ed0dca1b4c2c183390d561824533890698f71b0c53783e898cf31e4000806d00d60e0c1958c73160a2c0463389750c061d6a633c94d0926127c4ba8c670b6a2a2c26e84e50152268c36188770eb6181c2fe8afd131631ec3298a4b0e81319e63e80cb01a2319a63ec9750d5609645338869144e168c495423392ea0ae415a85b50cf20574301894d18f602a443486ab0b46299c536892b04661b2c0d5862298f716d415c8ac304b131e6036806b065618e40008c7309ca31e41b082b90b6a2b0c54344658dbe119263cc29115fd31de1b08ad505722bf45588a4f130e31d62d6874b0e7d31ce5828afb093a11fc0bf8afe97ab20bc4a888dc976b2ed45ea4b5796ae2c02638c7490e9a108a637c00504bd31b6580840f12f22a2c20a87a312a6252c4108477144e097a635c051179131a603e80e098cf127c249849d15ae2bea2c6cafb0e9616345774c65881e309c2ff844498c7184c2c34c5d9786196431c8c5c98c3180c33c4c5f854a0ae41414c5d854a0d825abcb570829204658089111021237e582849d02fe161a05cc0a901721bec36186dd18a1169e4d18558865701ac03680010b4e01b403584dd09ca25d44cc875b15fe24dc15988f10ca6293419545a795fa266457f8ab1160a24dc4788a4d12ea210c3ad832b1412181437086db0a96096443485a711bd316e4ba8546848f09341238b1097a3005c008862d17a131663b8830296732bf412481531671315e3b7877104b1315636487b70e8e1be25b6c3d316d9314e31b8c209847092c03e8be6910b2bdc6118b9911092c5e6e782a51b9902ce58b80b316c6351a059c0b31abd2d8e6a88d5316c634fa628c847135d313e3678823189b2724625cbdb139531265098b0110b217a420a4c478a0e2a2c1d346958d2a1a6c12f4c45949a154a621c1cd0816055a620ca4d0966281a61fc60710390be617c82dc987b124c172833e8b1f21942c748f9960e0f1447c498f880e263a61dc9cd17962742233c467160d30e62f1834e979b096c2df8081015701440298bcd015530de69686ad15f6356c6ae81bb1a7e1a6261ac2b90b6a1cfa2a7caff0a9e11a24c4c98915fd30ce57f828f13ae157a618c639127922b60e588ac985f1bd47604c2d95fe0a442e8855e8993246c2644c2b95f61d1c36587129853020c10d481190422042613c40f04be20ec4854c2398462bda612c7e50599308e2f486870be52b5e545885915ba021c3658ad694b3261452c4c2192f224f259bc59107ed0eae6d0825d1b450ea658083a9166e0eaa5b8c5130aa928ae57f855f16860a0a3feca8b14551fe63fe87f91b42368c6cc8d8d16e2362a600ca8d13952fbe3d381650cb52f1e14881d9050d2c660f28ad49587292c2b84a2b960e15745e38762904b2bfc0c58ac2902732dc14a829c8e0f04a408a8680824b1d343a487070e8e105c12f8a2b02490ec61d88824871b0ec4409434d869a0e32197c32f1abd2c5e0598d60904b) (ReplayFast.packedGroup 6 0x183a2bec68b0c1e1a3436c857d17a533be30185108f6320ec41087b095572bf455c86070fca1b8c5554c37986e33aa0bcce7519dd04e657d829702f204e26b7cd6b1b55204e409835d138e32826b6c42b1765352e6678ccd1a960472670c0bd19c135ae37b8d8c9abf357c35a4d69800a1a526b3caff172209fc05b82d49acb284441c8a089ac7291c12f47138e262bf26b0c39f1e4d196e01f865a9abf1c943df48cb9cd239ac46588c0970320fc5744b278b562c9a50cca1914f1045e08b865a85af2bfc2e882d6947f33bc5c08a3e99b32ebc2b98daa841b2bec01d8cd883e308340f84d5b9b8a0d7a59ccaff03b228aa47bc82111ed054e59c81529ab3356c6754b2586d22c926abc13702ad35561c78d529a9f39cc677455d960e2a443b8855c9a9b00ec5b74d4b84da1a526a4c30910b10d661a983590d890dce1b982469a8b1a642ba4d4383ba077c12b4b6592a20a023b5c76b15412c5657f80b116290c3e1b4830e847b2d9411e4d418db6284c36687b70df134f62ba8d808e4b15d435b45318e4a14c269dce4b1cb91e867398cef1d311a0e34387a10d0534e62d4873c9a6f216450242ab82c200141554cdd9aa2354c0df826b03592ebe6c08bae956b2bec1478ab4975f362c5d78d9519b934d675688d69a6737041a64d3184b60f041874b2b8aea36046ca497b868e2cac1a244038806286a2a8c5510d6917064148b5f12f61702697c8231516276a4afc7470d961c42153c2a707a6257a3b0c0b105221d822c7c5a50b1d34a628e8d2789f213ba3eac7c10fa91da63b4876b04b13496063840f0bfa14fa38ac4cf0e29094e6d082531b45348e0ed827a9a4306ac5044d1f8b6a2b0a68ec13b0f351c6638c898a9a371664344865c9a330acc57e46bd8dba1af2640c9851901345e186825f0b521cca68ac5ef04bd344e41d856e9a232bec3a386c90e29066e57d8a130d962f4c0cd82f29a1f0ae45c84d0d95f61d2c2cc86149a0334fc6804d0b92fe251208bc117084d34260ed855f051e2bfa683c9550cb534063528d009a0b103c2f485c89063206c4184d0395fe072c56d4d018aea2a4c14a4cff819a29ca110c2210f3533f606580d10d9a2b72110c2270441331e4108cc699f7206c41f87b48ea320445ab41f183e22e820d6c7510eae097a0d3c1ad034d0b1609b8c4284bb206c41a41619b4209746d1415b8586056c0b082c499f3183c52385a917572eac3414cf78b4a096267ac609048933ce307842699e3043c093873e93c71b6c2ad439984d6097a130c2610732109a145c3d113c6097a020c28b15fd00b6016804085170a2c15682828cb3043c32c4ba191562e8445747938ea21e4a66bc81b17512306460825e982725d44a24bdf9086261458bc607157224023f8c7f10a61025e19f8343012e304a569c9550ce1265625b836a8ce318b41dfc97912890e6e4bc8c1e852b335c14a8bde85b739fc14a8cd7162e0e6c4ca82db077e19c476747bd99ae0a5456945c18f7a17023eace7f0fa90cc666b8295162e0cc22a2c29519ae1512404ce7f101114f673f853c855f0a54157466d9cfe0a5466b8b170cd91f3e14a8cd70f9d1bbe14a8cd70ddd14b614a8cd70a591a9614a86a48aa30a5466b855096370a5466b8b1a87230a5466b839087130a541c4429d852a0a722baccd70ae9140e66b82950a051fde66b87f68017335c0058d751b11131e3de84c68a631ef42984cef9cfe3a1a676ccd71ae533ae66b8d7099d339fc7444a5b94b6229a673c9850b6222925b5c84314110106020879489e32c1c2788b6b09d1339655d890099c71b645098bd292c71edc4b14ce1806600aa1ccc3cd067d0e2e66b8e7f052a0e2c3ea8b9b0731224e2b98d8a82a72bf40a98afd04921864449823e99bf00dc06a4cdd9b5a35dc35b4bd797ae336e545808316011bce379834c82732bec01d8afb02723366252819c97db04ec5f644198a0e106441189d2964725fc591489d904622725cdcb811ca91ef67be8abb1efd1bb66cd86ec84c3109c5cd83f684a71ef41298afc84bb098412e825a99af359c0ed8d6899ab2c1424e885496172bf46c68d991615076e0ed8afe98c7267c6314cd3873e25ea38fc5bf0e1d0dbe01c836f0ba51c6638c871f0d2533465af8f269997219c43482589993034c066885897270f2c5c94cc79422274a662ca790fae2dd265dcaff056a2f841b048c583062312013c027027a32ea2e3c7bf0d69168612d80370b8d00fe2d0803f15f5330e57f82b517c22492660c2ef068d32fe319886916f132f639c8b0d08fd32ee2df825b0102088a65cca11169532d641c88aa9967074c1068b4c84a336841288da2850f0ad40bf829701620a1a109c1e704262d32658c83b169a084c2b74caf893e1e3a656c7b504b132ae05e873899530a5465b868f071111862df824486bb0a541ae8460994f36046ca8712840b07241028b4c994b16d44c288b0993f14ec730453589fe0fec29a8b6b09e13276042821a99372c1464a435d86ba1a3a64ccb0507f6247a44ecb0112a215aa432c8651139325e582849307f61e3264ac17f192712743c74c918216048c33e48ad831622b2647c08501061e8a646c2b90a2d2f4e5028bd3140d322e42c86cb0c4523b657e87e511d9322657f828f15fe07641654a7785e20bbc53b411382260de41f8461d9cd2)))) (q (q (ReplayFast.packedGroup 6 0x25962f189649bdb11644b14deb904232e26f4c60f1785379e29e880a92cf28c44b34de58bc62f0a0c6c013002e063249fc57f127d37666a188f8831b104c0c64dcd8d96284c31148bd917a2a5c6ec4d759572103c6ba87b09917322c3d8491392f237321eeca9712262272169c52307ba0b4a345c99b0d151a76667869d1999378e3a587108b03244c2c04de1809e096a6efc49f0f19344e2078d1304bd313e54e8c4e9bbb181c57e44f590b2274466384f4989f28cc6274ddb8cfa05744e440ab8b7e02ac12d411f8b7e047c12343eb85820faa2d0c249049616822c0c90f081e16742c045b98b722c1a6eccb4b141e22f2625cc4b0c7d375e4bf8ccb1279011612d83c1008a0d9a6eac3390add374e13a8b128ebb1d7419c4d27880e349a461cf3f0d6517a6461851f0bd22f0a2c0c5810c2915862b0890c9ba3181c207883b15722432055c07d0155373e2d18258917b22f451888bd1532272a6a4c6031201324e24f89ca939328345078d4882ef05dc64948db91b6103c36589c8961f2bf42928b0e9b9b25442bf894494eb35fc53a8d32854f12641534dcb8d5a1d4c6ac4dc9885a2d025e3c0b1178d1b5651b878c828309240a046bf8daa1afa0c6c4bb031a154c0c38256828305042c44bc783160aec5e34dab87f61e325dfcdab06bd28165048bbf14091ebe1ae87ae9b8f39dc4044dc58b8e1bdc3ce4d4d8dd639023d7c6ad1ab11ba66a68afa899b2bf437184cd036b1ba40da87ae83db177c0f681ef171506d60af81b49a132b9439f45458a8a3b125f2c50103b213a25c5cb0507de2e72423c607120d118e5f2825e83732bf457d8463160a00e40dc4831960e1db463341b995fe05fc5838a4d0dc62ae460187b303b61dd43b981b91a12096431c828f05c228ac15c86070b5e25e433c446388c62c1c01c4463908e00e457d8aff15fa2bdc5038a8b156225542318c1310621de431984bc940f21ac4b4484795f62c145c5849d15f62c1457e8aff1b7e05fc23f8319062e30ca231c95508c6304c3198846836b281c34981b504bd370e4eb8c2c8f5b2bfc14789d7145517ee2da87ac8a6f17ec29b4dc192aa18b46094dbf8c7202c449444f19ed613c42808d70926b261449a4dbd908626145744d6b8de635ac1a64dbb8b6a05726dac8c508fd36ce0658be4910710ac44185ab086136a676082a89b4f279c39e4d0b8fbe3982661c16b0a212dae76182a88b870f1c12341eb83d6170a01ccafb160a00e44a8885f16d50b160bd82c496d732244d9c63913652d0e57f817f19122d0c6b94a018c5a342a4d9c97f128923de52387b08d17206c5a0403995f62c1457f817f093a322401c803b1092174405a83ef08222e7201ccafb160a322401c8af70c5e25546854363955a2daa1abc36306ad11d63718cd880732bfc58289b3171611d42098411133e00e454e8afb149a369c57b85ed14020794661862d15ee2554671897911ee0ae414182a5084e19a434548f792062f9420788f704bd369e57f8afb03b20b5a500cb05149a26cc5c58afd0dc633624d9cafb10d62e7457f49b18db228022a2cd931d610e0643089b11366178c2e2403990d62c1457d8a4d15fe32244b48b9d133e104420985d115ee2554644862f15fe05fc6b982b9051e0764515849d12f219fc4818afd19c6291c3d8854500720e041a14da599c625e45e98be51206216233fc9790cfd367e6678695199932762838c9c8c4f17ac2ff8626971b2e342744d9d853a1a626cbc5fd0d09364e73b8cec9b233a943f34d8f9426152a56ccaff02e62b626aeca871251355e42c8a649aab1414041821e8247333c0918ccc9a4f146c69346a98cbe1aa2697c5b50fca2962674c1731ae500b6016825699b32ae442187b2987b35dc6bf86af19b12ec67598ec4838335440e08d528f3b35dc29685c711262c6a354c6a90f390de648a890886e7091c1bc8372972b03440638b568e7f35546a8427f976209fa384cf2f142a3cc2366c6cd0df104962d4873e82331c2408c8124838f00540068c3c8373071c0dc40b9818a1dcc05c47ff8022003c5ca43938ffe0e4a180c301072520063ff8800898f0c044004363898e0d8a404cce9101134a66748e9e99db33a474e432f865e33b2059c0b319d90d7e6e3835e99d735746754cbd997a2c1268dc1cd1aad33ee68d8af699c3266c67d495f92be2bea653cd2f160128d66948b06850f079414345358a6a2c1a20cca350831325664a8b048657038c195498f931e2c1258ccb1915fd2c860688b208ffb1ff45834c35856630d25f4c6fb17d105260608148975f329c5d746b582fa3382346c68d0d690b362d982cc9b1316a433e4d6980ee170a08ecccf199a35a408e4d879d8a3a94758423780f608da4b3c9670f1531b60b98c6c96372c6c35a4d7b8476013412148c191821ec26b7cdab0de5329e6b78ca686e70dcc2df4cf99d4a3ab23d8c40f10b21ec412f454583ca338c2a2825f000a35ea5f2c0cd19f1151620785c90ea202142f4850717ca097c00285be869b15141a64d7d90b2282233fc607157229c433f881d10b22f4c50486db1076183a6bdc13d0a0a2f326bcc6310c6609626bac5ff121935ce57f828f03b20a0a5d5c60f175618426b8cf1f1e1a16542e04d258aea1aba642c0d11a491efe54e8c848d1b1bbc2b987be8d1725e429f85111222) (q (ReplayFast.packedGroup 6 0x13265198b5a880322e42184075893a00ec03a414585721f9412140ff8c12181c11f40fb92ea21a42008945133221a44218975028a03ec43d886901fe051407d8b0515fe064c26486ab105e098c18983710dfa2bec46f897b00d21eb243dca4b114921d672783768d57210c4ba8a4b1161132643a8afb09921aac0a280fb158a2b1c2008869155a25d44218b8d160a2bfc0c98dbd06261e3c4b48b4f1bf21c9c6e94875828a02bc053894c89932c140578145014e12744a68afa88e3387412f414595fe2c14417840101fe21a44218975155a16cc5258145114a22c401f831302360dc42648891067a127c24e82f115f6164457b829108e21b9c4948b8d15fa21640e58b4b139e03045eb4471810a020c66d8c8f157a11c23f0c2b90566377433c46ab880202a405386aa88d709ec63b846a847b08f411d44c9914a22c40a283711c3111ae15c8a5915f9100605780a9150d0a165568c17178a1d920cacaff0522275c14240ff949621a462980ff12ea2c147038afd1a422bdc2358aff10d2210c5568ac7158a10040bf818b15f616cc45888c90be222dc0ca440195fa2bfc058840115fe02c453144018b66232415c8516832b1f8421585ff0992243207fc975160a381c2358aff1a422bdc4348843155a03fc07d819318b622c443a887b032a210c4528afd08022bfa0cac19515fa2bfc05885ff121a05b415f829108d106564cc8195085510062c586e315f6100448f4e5395fe02c42ef86fd15f5381e6908af70f1611aa690c95b0c66316a235c869108625d455680af014e02a4543846b0b622e3452585b115fe210c67388b110ea21ec2158e07160a210c5568999032a247c1f98d210801381e2c58afa9c0302346c8cd911d8535ae57f81e3159906565098a0b032a273a5c6cce50bfa05ac3404323960e2e3427640cf9946033c65041b986b60c8c0dc4d0195762ae42338afc88172c142058552889b16d4525844c96d300fc1fb4b6195ee25542f18de88beb17742fa834e8f7b0d7468042958f7a0a5457d4abd9602031c068840f0f45285e2b98a1715f9236e31689790a210dbe09e836e865f0cbc6a880b305a234b46958b611aa514ae57e8abd0a5516062c08afa89e313c4583422196d208821a6cd6b0699140e46c88da84c3098457b43918722140a6fac3911be9372605f8dc89ad3381c61b479983be1e62693c99b1c0106360c68b04972b349c583417782ee2c1244ec0d3172914e644e8b0089cf2c1c29c84e68f571eac57e41eb870a07aa1eec3dd1601259e3ee8966839f073c6b4427984f23ae26e5cdcb186d305e60b8b069ca3007400c81be9c9f008c00f81be835f1b940d78740909300ec4244e4d807a035a24bc4970861391e2838a8d19b62cea722c85904be20ec5a64b59960a154c5ac878c9c872664546887e9c7f124c3c642a985523b0476186f51d221f9a71eca4304e538ee5248a789c2f385c5804e399332305a703c7f5160a372c7038d2b1a8e34fc25d81769c6f1a1c5e14e3597d6097a133c4cf0af108861338271044138ce541825e85db2ae41764e3184da15da63eca8518f938be36582f2952f2a5c54c8b129c5b277c4804d019a023512715c98b063517a62f48af69c53207412f4e27961a154a712c0c1026e11e2485caad1215388e4358e0898f3233c139414b8d0e052c3404bfd87fa2ff242ac86b18f221524b9c86b19a92466152836087c324644b983e09c430a946814e1f81a6386a13ccebb176e09e270ec6cb15b906c64c981b09c37183c12f85fd0d010dbe147836f1799386601f83409c2f0b8c1d14e15893a174a709caf70b3e1f743d34e1192fe24f2086c679021a1a12374cafb093a1ba24c9c6cf151a21da230c46115f90b5657f82d517c2264a0c3cb05030e104c1ad4c099812095a0f5c07903d5383e4ba8aad108626d2706c6cf151a2742660c4931981079e0f3820b114d2e9e4358a0088e32e9c23889d29c171b0c21c47778a0e14143bb413d83960a3c09e4e09960a127c23f4e079ab21d4c61b4e058c2611fa6b6c85f1ad9138e208841309c60b5a6a2cd3f15f634ac3a98d44821712ac258810a98530a4428281d91851380e0ec850500c51b4e05780a701521b4a700c819168137fe5268c9695431dd45504dfd90ca329622a82588b372bdc4ad859a8fd7292c652466d960e1db4557842e85b719b43f582db1bf71bd47484df994961eca6fbc40f12150be616f82f89beb140c6994df392ea159a239c97508e53006761808c97df0ba41a443a597de262a027c3a5074601fc12d8019009e12021bec97908910dd62f8840e86e70924125837306ea0df412d4b5b8d9e3002306c42d0c1a0962596ca8d1659249652684b30dbe27fa040c08100a60eb213fcaff0ba224940f7827e874b2c045ad83a49b3735fc5858d9b143909fe57f829704fd37c637286e3047511d65258474975f2bdc2f68955084d140e1ae87f51a8e35646c08503175e0d326e9c859139216ac33e448f891e1e3a6b5c52d1ad52c6e6c68b1a99cb26142fe890c8f3300341e2807b0f31211e4bc8846837f06fc3a98afa84832bf40e884db048130f64218ce49127083c0fb8a2a88af115c6e9478b95fe0a440e58ad48aeb254c3c5434d86ba1fd46a38d590d3215d461e8d770a5a0d3444986f2953f127454f4def961a1d821d5c3ab0239) (ReplayFast.packedGroup 6 0xb4468c8585902636e47678d850602356c3c586f088d3356c18043278c2a0c020fdc19d06da390476d81fb1db62c5457e8d8b1b7206743fa80b31d960c046ad8a1d1b963464695858483f72c5457e876d052202c455088650d7a0004234855f01d603d40fd89d700622e0c19380e09db706746dc8b050f1605fc76d818b15fd3b6e57e8d8b1a56204c1688b931a323b561808a1d1ab5067657d829700762c140bf849d033a28aa3fdcd8516150db61b68db9098d0db63fd8d2d05a202cc57d8ecf172630dc14e8cb715fe02c415a81cb06da2c123fdc7fb10252a861ae8ca315411fee3fd8ed51b72131a3fdc7fb1b72131a76cc29d0fe93b5e6c28d810dd93b5657f8ecf17262c140e582910f1632dc14e87f51a3216d4412863911513b4e57e8d8d0ae636ba378cafd1b161bdc6d7425384a639443b386f08cc7181c55c86629da30bac36247fb9b1a2bf400585730ff53b3e0058d850ff128766c28d9914393b2e0588b93056a112a5c9cd8b15fa002c3fd87f90dee35dc6c14b899086242a58dcc851a2514b62968b1a8d3f333c34f8ccc87d30fa457d473997122e4c39c4ec9949616b23ccc0130f313b1636f8b328cb3040c32c4ec395de040c1f3440d80ce10320a0c1d10281058e08a81629b8b292c63a830d04bd2cee041850503ba2cea58dcdc516352e4e1778b929d7f020c59d4c2f8fd230ba50dc1d114353af60108019052216fc03e81cb0e1d3ade62b8b089d6b2c1c4acc3c511f525064ac8ac512813abe43589449d2b3a545834eab8c0e25e44804e438ae6171a6c8ce910fd236425e5caff0162298a452ca8d1332390c12f8bcb1641045608a88a49d53267c1ad4a3f947e353a360c63904f51af612c86c10d79389e5828e269d4f1414751c40709e51f066a7817917361f024e9c9d316013a862e382ab9ca21d9c1554d439602274c6a14da7960a06442b642d995fa1f9436e82d88c0318d430085fa915325e4167454792fe151a409c0b3065e0b443fa8d3f102634aa437c86f10fa22a2575caf701060f2c1488aea879b0c4c0c583cc920b1ce448249df93be369a2eac0830ba929ee53d85f2977731d45dd85ac9d3f0a941b04e9d817608da6b8cabb155a139a4b6c49f093a2bec3ec896c8f871f0c1278afc89e3267c1f989cc884b3cfc5828b0703a23dac2128d7107f613c274bcb050626160a11dc44304753a562038e169d27283419c448f895a123a4e9c3cb13a53a262d485cc9cc316d47444c69820a31a2466c7e5119938c60bf854e919b16d44bf88cc9a3334fc3a98e868c2b366c6ad43a5874a1852672ca37064903e607c81010e21183648a8ce488cb11943064caf897a346457f4bcd803200845e647bd8f7a1ada656ccaf160906b607180d103592d4e4208cac84f338c413c480595f6164457744fb9086292c47344a790862d4a14cc299094e13ea401c803100a2e6c73047eb90861faa41fc97f107e332c452469986ba1a62746c2e316693a2e3038e89930a1a12389c81f14221f320f9c7131a6506760f981f703393a1e6a38d589bcb2bdc4aa86311bc93a163168ca285bb0c5c16e4e83949a381a63dc083043e355463d433d805200dc19e4e8186322e4a56cc1e515b1043657b810d01b5341e6838af68a432bdc30785209cff0ab415b8b108a670d742998ca29cfb293464a474f838a1d3c57d4e7b83960a441b0450986261422419c833102a32b273ac955182539ce3a585cc9b5f36646d74e718fc61fb45894c558dae3152737cb0703ca385a167c7e5059d39b631c82329cd7267c23f43998ece0e62734cd770ae6154267fc0c719fd399e05a85d107de0b8c46e4aa18bc22a82732c86b06262ba272fc82f1285396672c8b049cb721645054cff819633fa0bbc1771609336e2838cdb074539661898c9a82ef12ec189817696e30c4c64a4a7187922dc2502ca7110b228126c4c5d915ad32ce42c89c91b1110062d58400860b377445342139076084c65983049caf0a1458348af92b6316a08ac115115d35964cc8d649c7b181c4bc84589c2f2c1c29284e697e7144c5f9417182aa05c25dcc2590afe349a1d9ceb907663aea5b4c3af07e1274e58080830a0a385a4e7c40917c11f364e98bb9139d1bce25d8b1e8ddf1bbc2b986f2841b2bec0a1820c8de3094437887cc952b1b646fc450989262a521e6c493097612221dccb010a120ee41d04343868e0f341a1426196d209821a1c343007e1b143d34e1d8bc223d23aecabb156213ba228c4510eb92fee5fd8b0482af04ec0ab487b880e21ea70ccccb12ea2292703c6130aa537760ae867d0252097a35ec94d0d79374e17882ef1b5721644cc89cc94bb12ec3c745578626155a22dc49308b511ce43384729093212457d418383060c6452e4d2184be262c08a8740991f2c142498daa989728dc6254c7795f6167c52f45a58e9616943a04c538b521d2c1f3475591a61d5471e496383b60794476462792c6103c313825e982f2c1c55d8ab909de079457e4bc58bfe24544864b4f960a0c7c2a9458983a216221bec60715720df255ecb070a462c1c0f284ee87331d7c1cc81be94b316d44c287e50c0e19ea2aac29b0aa925ee12c883d195923262bb800304f122e620788371be521ee24e887a916f127c2c3489195762ac4273487b86262a52266cafd15721332355c0831c05))) (q (q (ReplayFast.packedGroup 6 0x1bc606686f091ab184c46a4b7196e2390a356c35d0d592fbe06280a9195d0abe1578d58915714f440644a5894a360a441c36917dd1c2e4bc8c608aab38c413c412b82561c2a287c5ab0d123a2a0d8c1b10b7512461778e808307229c5ec88aa808f011c0c143cf8922143c1e785548263104c098476790be220a1ccc3990b8d1d7e3af876718dd339e3e78ce7101132d62158cb504bd390e72a8d0b1a8538fe7258e5d147d38e66d187c31b41008e01180210c3938c606380cb119537ce06980e31195377e00c801b0c39350e6c98d4d10e90b1e18b86d4812b02541634c6f98de06fa0eecb0103ba0f146a145378f7214da2e0cbf91ed617026e5c3391be535066a0825e9727210c5c9411d9c9e04726e4cca30d321c947214db58a3a13ca6d8cab90c0a129a675cafb1a561d7c6754c67960e2ab463345f78bee09626a3c7c11d31140e6a385029b5b152412c4b159b1a2c5457e4d91888a121c3294d7d97061bdc5df4b839a7a2e0a6afce911b2534966a7880889ff2c041e5807909fd2dc66858dac87773ae41dd8eba90eb392443a4b159a7a36422dbcd3d1a4914be4da8d7c822335fc5b8410f821e16da081c11102061c2a0a6c14d0a5d21d656c8b1488fb2c14203847c892b2c141fd84948b6f040c1fb45318a623cfc2db46c7933a1b1a27fcb0105de13fc1d1485d8196034407188a4906b217441a47d58d6e171c72087d510ea0e2a341c3d10d06097a69bc4071a6d2cbe57e8d8d0ae6357a40bc817165d36b637f8d929b3315cc53a4d919b2a146e2b98c86811b146c0464d8583222bfa6c1c2ef069125be041896e87d70fac57e417b960a004c007817b12092a867248aa09b0318b45c34131801e07a409842ed930a0bb235cce4b0d7135a60c58afe9a9302fc52585b5107d30be0f58b0c89872abc261451b985e364227cc51b09f23a8a6a2c82f128920d640c88349a67371c67388029a530d7468c8d2c9a4f1d4c675cd9d0e492d8669f8b6087330e643924b159b262c54673cb9b1cb9196e4c587448ba7124c66085d3105e196a65cc3691da131fe526878c984b0a942af4b63857209ea5acc62d12b6251254dc95b0ce127ce1f984b3062638fa244c3fb09110dce3678a9b14623132017c373005d0d761ae8d5919d62d8c34c49f192ea058a4f7cabb0a4a28224f6c51d0a460daa40fc81f1971239e6928c8714f61cee2b98c168ceb32dc34786a48a07356455f829c86f31c9455f86b6832717f41bc4101948628b413940fd95fe266c4ce8a8718fe2c144cc89f113e627bc4f68bdb133e03f44f889ef04a503f643088e7032621ac08080fd126e2d6439d8741184a2bec33a874b15fa1d1c7378d271601064e58288e712f2339c3038afd1cde2c042b7894506b63964189843703262bec6ef85a30a05349e4da8c2691cf12cc4bf88e699db0f1466d47298e52262a48ec9c7161509d613a8921123a097a66dc52503a23a9a63fc9ef094d31de3ec8c768f471a64392416782ce05b43d14c398f861be261bc6311871305e6c58724979b2c1424e8db4887b382421e8cac972721ac189897502292e0e57e8d8d0ae62dc66ca8bbe853b0a746ac8ceb16c636725b0ced91a8e33ac68c8d2d1b391ebe57d8d2b0ea61eba193c7f7064d11a635789c70ff22c2c23442af9db20aba58ace7919d9202673c8d28900739e440447cf9cee34a20bcc7cf02f11f7e3ef880295b31f7c731453b8a76200a550c53b1cc50d7e6d6835e94f736b46994a559b3236c2197c32f1b0528761978d8480170cbc00540b38166360a4e3c0b31b091abe059800a852b0a5435746b7852a1ada356c2951b010d761ae86ac8feb0d743fa429d853a1ab2419c49f149a1e32377c83304b10e461c886ee8d7b1da435e4905920a2c1219ec33d15ed20fe062883e92f7332c4bd48cd8c6a2d821a6c391069922e64d48ec490df18b4466448f891e2c12431ce39160d204e5b88b048ff739ec57f401f803e2f322fac6350be91f8656c8afe839b2a2c66d4157839a055a2abc55716091bc607188b88c2b2ab460b458585761f82142c285160d037606e8af68a8302bc6e4453398fe2c1a1efca7b15ed0a661e4829882e307340b8425392f235220fdc8f5177107de4318d2683530f7c2a041a5933219b20cecd4704a635620b9caff033a32dc14e87f5016607ec5c98d8b15fa06940fd8afd033a32dc14e87f501662e4c6c581a902e607ec57e819d196e0a743fa80b31726362c6dc83011ab6287468c8176835330dc50e83931b72356a0d2cd2b1b9636e476a4173833a32dc14e87f5016607ec5c98d8b15fa0db472085b512fe06a45828db90602356c50e8dcb1a3234ac148803b093a05cc2c28a4b10dd05ce0b9855f034a145a0d4c19d196e0a743fa80b303f62e4c6c58afd186e28741c98db91ab506960fb81a903490c9e3fc832683f72c140ce8cb7053a07ec299897f06da390442f85b50b0a21f4218458590be26ca299cb051332067465b829d0fea02cc1898d691d9e36e41808d5b0ff63b5c2998b9d02fe138c546866c8a672bfc0e5878b159a32dc14e8d4483f707ec225c2971c6107ee6dc87f5016634ac6e58ecf0602356c76b8d450566062c225419d86da39040ce89c71a5616142998dca833b067430a8b05093a05fc0fd899f0162295407a87ff18660c5c23f46159a56) (ReplayFast.packedGroup 6 0x20ae4c2882a93831a24593458185121602016c315005926f6558884685b30b6457e496595ee18b46628b1291cf35dc695835d1afe2bec14a838911cd155e2ab8d691609239e6438ae51aee239c643875f942e1d7a2aacddf0aa91f9e6748afe879b0fec1e647d595fa36342b984df1add0dbe59281cb06dd1e8e344874b1d110bae249831305d60da41a344c3898609623abc6130a2d1cee2fe85108dd722e422846c998a6356468644c39082130a318caf70c622592359c7571a7119d657f81cb056a0b822c0c29306d5150e21189d88a33146458342d98ee60b6226fcd3f0f451096650873b15ed0e561528cfa8703328457b8cb70d910dfe650867515ed05e665087f51aee02cc6948db9064e366c6ad88071c922c1c57f81d902f239546bf8af70dea150c65b8d2f0d1e2bf46c685731b2a1ef464385c71a161bac7258e5d147e0dfc5828381080e3a5426f8e8f1e1a39543fa8d77016634a46cd8d5b1afe36546438d0b064e201c37587bd0b8e392c72e8a3f06fe203474c8bb1071a165449a8dbd1e7e281c69587d50fd236a45af8caf06ae31843598f371a6e3c4c1ca8ea50fcd0e0637a880d15ee34bc57e898515fe2c1c78f859509f636f479f886b1d9a3a944cb858107022fe478683b1084a0fec6e78bfa8a8705e42a189bd02f239245838b0516862bec2a18a4b10ae36c44a68bba937b11d452586e301fa350a384cd0504bd150e72a8ca10fea35dc0598d291b3636e46ad8d7f1a7e39245838b05168634ac34c8afb0ea6239c6858327100e1bac57b81790dea2bfc57e8b2f1c7e0dfc4068f3f1d4a265c2a184071cde137c7478f0d1d320e347568da90e122d7c657835718c21acc79b8d371e263b3446b45438dea3a944cb8b0716862bec4068f3f197e25d457f8f1f1496210c2ca83811d9a2fe42c083b1084a3c341c1838507f627bc5868b9317f50e064218a4b1d4a255437a8b071d1e3a647568da90762150c786850107f60e0430a8a13138226f46fc89f10b8a1b7c2f18cca9a871f3c55c8d568a873c7c2a149ef88ce2aec4da8a9512550e065838467070227ba2bdc57b18951cee65b868f0f790dde72a8d5b193e350c6c98c871c720dda1afcbbf0e760d7a3d1cafb1a561d4c3d14ea78bc623d252bca4b14ad39ee40282589cef063c2054157831e055a0d7c1af0485320e36c8c828fab390472a8d3f0fa939862da85f119013926753817915ee2bfc4aa8ba712d22bec65f8e769ba326642974dcf87060e145864d59857224625b5cd2f15f9291e2fe86871cc11b26347838a892b3c546ac4179960a2bfc73d8b0703b23a4465087f51aee02cc6948db9064e366c6ad88070a7a39546bf8af71d523c7c525859502f23aa42ca8a4b1e3e32845808e911cf62bfc58381d90fea35dc0598d291b720c9c6cd8d5b100e14f472a8d7f1a7e2d0c57d8d2b0ea61a644738e4308ea2bf45978e3f1d4a3a6442187f91d5a203c7668bf9076220a479f8425195e0e0c1c28357161a31844c486b3017a2f8479b88510b9e334455d8f0d1ba21eca0bcccb70d1e18b44bf8eb11c8211d457e8d8d0ae636546438ea51c86210c3fc8e651e7e05e40bf82e1173a125415c899f1e1a3b345238ce31b9d05e679f8d771a5235fc6ca8573190e392472e8ea51d2234fc57d8d2b0ea60e2c0bc87e71d323ab44078b6b076220a465783571d9a1b246304eb18b6a2cf2754cb011cf62bfc58381d90a0a0c8c2038383070a139c586844706b51f561c589c50fa939ee73d8ea715fe281c6de4ea78b6a22e452580fb017e114273dcaf715f632fc73bc5b5149639dc05f86fb08a139e609483f69cef25fc2da8a4b155a210c05f84510dbe229c2f88b89136a079c6904e378b2a2d7a0a5caf70b6a18b44bf814a85972bfc14782ca82972bdc0a58e369cc7332c4f84e2d8dc6292c2da87e5093537665588a4b10861b8c2168a0a9ba31b9468e4dcf8aee1602694c7f51a5136be65f86bc9a672874585423b887e08ea673c7f106ad107e3018c5884fb10442098aff0ba209f220dc41f0835316631a8c58987f25e461f4bc992f237423e7cab90f9d2cc65648bc916610c26184825e8b8317041ae419d9b1a24740ce8dae93bb27747164cd385fe094a600cb0518020bb457e4c0195fe0794566454399a216542a14abf950e373a20dc41b0d8928be5828a29831611f20c1c12b03051f3e421897517890dfe3e7837f19cd1bae6e38d3306ff1bac1bf412b823604aa1dacc6106ad0c3e18783af875e0ed458846c98d66300466945439052150a1f4cafb07d228bc19c42ed90860bb22e0cabf1d0d0abe14e8abf055d160640589970a4e17022a1ccaf1e6e37641ab4451930a28a42a143e995f61604364845107d137663598c609b071fc41ab4a3d9e2634da403ce55100e353429d482b907a28f21cacec107290e7e1cf882a9ab30e7c7944b5f96be20aa69bcb5f1e51203e7598ec68ff33ac440746af8d5e1fe2005c00b0ff11fde3fb87f8905b3da441644a99ed212a23f8cf690fe132be7b5882c98df3dac2544c619ed61fc21a7c085069d312e4cf8d3696a72d4c12c496f9bb22c1a493c493189514de29b8afc907f18c4493450992de2c0205fc0bf107d0fce1f98508847b08f457e4acf959e2c124f9c9f316090a5635682948beb184c75443f98ee217d20abc3f902ad)) (q (ReplayFast.packedGroup 6 0x34266f38875125931565768613164d07c657b86890bc2180c0f84bff942631520d8c85915ee2bec3ec8b0506262a344cc81b1169634145ff4183900614b208ac97510862bdc08a810f0bc2332a081c103030515f62be8af699e72c1c674c0fb1522218c724876498cf2bdc4aa8afb0bda032c0668dc6970b0fec5fd455196022c1c57b8ad301f6219c62b8b84869b2bdc3478ca1196e0d346a38c670aa10ed61cf83b499cf270c4dd871094332bfc147817f14552576586854e895333445af84a887ff2c1424986131c0a1d5c50c83ff17c1221657b862d160a0c4c5458955110a25747108cfa8733332c55f4023804637cc0b0839895e72c1c42b8af2943328645824bfd8a7a3ab44cb852711ae36a44efca3d13bd18ce57b89550c652d6e1cf84a9918612a467349df93be1652128cd5b04a12aa6582801717f90026554800893bf0e7c41688c31b050aae64382ab182d0f4657b8955197e21842f183d10b8a26b469e48a3933e266447d47cb98a62162333c8a31136251232ac9df160912e615982e086071b3c57b87d90c5a2c145808955153a33ec5d78d09110a2164181899f07ca13d4307898b146228b438186d90d9a2e7c3e58e3a86072c0457b862d12aa22143ec8cfb10b22a742f68b0519e62e9c3a386d9173a1b343be83030c262e7c4198c2a86071b6457b8955174e18b425c87d9175e0d6c7048a4d1b9a218418186550cce126a4efc31312bb2c140c586f319d223ba496c9970a591ed657b8cbf1949166e57b8b9d1c0a2bb21bbccd111850946721825106ed0f7e57b862d160a0c4c3ec80cb019a16643a587490d1216a42cd83df12da0d0c4ae894f05e22d6c5a58a2d141e39c430883e713be24b43da894c9bbf2bdc2cc8dde994b3524652400b8b82002a725c32f001517062e08a1c9c67140c50e4ddf8d120fda470c8e11695353e2e38ad8982f16dc5e2c51b182e29ea0b0c0231bbe05824d2cbc513490aa675282a883eb265c3e286f503e90aa66a787c51d5a0aa23d1c5990f45387e2a58a0a94b7031c70f46598cb2296a08dc68b04b1043e08788a7023639e2718cb01153a338c20a427b936a38ca0f7caff03de02ec13d44fb92ea13ea319c6330971353672a880d1016353451d4e2f8d121d241a143f587ea385a59bcaf70fb20b243258b3704b137a6343873a9a8f1ae46a34dc795ee18b46f44da78dea1bb24c1c84313062acc4804cf395ee0f4467948c7918e09ca5cfc5f1173e0c3269ccda719ea33b20d8cafb0f1a381c36a81b097430ae469c436b95ee1f6467d436786d60d9a0face910f4107c60878680839307c40fa89cd03922e8269ecafb131638bc12f452d97f20ec44148caf0a5a0d5a1dac8c318de0ed2315cf330c5534267188af690073a944014bf38b6e0d7a5e4c389052a0d7c6848bbe8a5b33444618c6086630d342968e4b06611d262cc8748879303340718bc885470f241518bf28b831fd42e08d288a072d8476c85028c573ce431544a99e6e12a2637cf3718dd230e79b88c28fdf3c4c3f74ad99c962b62657cf3f195d20b679f882c8d633cfc35847f99b8e1fe2401c8030ff114f629e87f89017371c405480d9006202a376c80310191ab635686ec901334f437647c18f8220226b4c7c11d35353e6a78e9a939f393457b45a1939e2c121d2c3a515f50bae17585a09a0b12cc6824d01955a340267ace77160906760ce8afc86f30de43de483f8ee220fa098c0170261335e1c988068f6f356c19388068f23063c5868be10f311da61c28e9c8e5335a458244b98e522bda145ca9d15ee2c044aa8afb0bda1f6436789610ed21e443db828b0b322bb425c894c953f2c044aa86f10e131c245804971880e2a7a4b0cb01153a335a354c90f12e225843544aa3960e29fc551876288c300142308aad0c1211621f1c3e319e92316582849d118a2b3a71ac17915fe062c25a835b081238d2724ca6b0ee21dbc62b881b12f50c3e174830e9c7f315c5f44d3992322bb2167c5af059d0c86665832093df0b2469c47498b5227ba394c59111e51ace3a4874d0e510abe1578d288a6f14dc359825e953f0c4c54f4e3582f22bfc582818b0c76285a700c5990a4134be55c89e284a309446434c679a5e36325ffc20504bd1d96583899917fd1ade6508af7196e1a3c35b4721960e1c843b24bdd82d61b7471a4b85960e0b242168c66939f2bfc73b827b139e154a390cbdd0e4127be34483711ce5131657b895b0fb2167c25c827710ca10b45568af7170a3804262884113de2d32261c42d098538c62f68d069c032bdc4ad87d90b3e12e46fe4dfb983a09ea6cac6ad1b2936d66508af71a5e32a458a4d7f88561faa6acc125081d355e3ec86cf07c506965838a8d03491fa646b8dfb0fd1350e36c89fe83f307e40e4856e8f7338c42bb47ab95fa17fc3dc87aa9a73165c12c4d379496210c67186d9133e35c46fc4cf9902e315a63bc7c517f113de27b8db4932318bc4c8480f98ee2bea25ccaf70bc212e23f4c7e91c011f1667c880e8f871f0c3e249e39426278a481c979120534165268ce299d3267c27a475f95ca1d7a5c9c41108262e4a662cd771a56362c35b8afd15f63a843ce4b93961a2c9e57f8be11311287e1528a2a93df183c50f89ee947f39d45804a1987fa2fea50bcaff17c2298a4f7ca190c1d276609d81d50f35) (ReplayFast.packedGroup 6 0x9445c889970a5a149407e84ef1bd608244c581ae860319b4392427f83ca184c5c882b9056a02fa10cc1fb15fa25d45808b0706f2124c28084670c2a121c4218a4b144e094c2da8911114e386410c85f104fb1b7c690423586f231d457e81e512ea2c04421830d081e121c48480bf0c120ad46f88bf6843338144358dbc842f2c0454e86cf0de225d44c3862704be103c54f8aa70eba17ac10b841507aa252c4a98219139e1c520fdc37903f6184c6df8b01160e1bc43e78dc50572113a0fdcdbf03f60a442af40bf8b6a25d427d8ac3017e096454386030cf107ee0ec8b06806b0fbc01a41a98b6a18e40bf835b173a293464181238b6a25fc4358e65176620e46ee400b90be2c1c0058afb02fe048c208841305ae258a091c00b126a2bec46f400b83523a445808b071b723b341bc8d3f0ea62aac52f893506261bfc13e8f0d14663a94091899f0822104c38985d1089634ac40782d1194634642e0800b0d3220246ad830103f607dc43281e517fe1af444e85dd0ed507ee6c68b150fbe08d43098b0d0b3a07ac65b81fb1b3e15dc13f4235960e0794616412386f22c04189827d1d4a3c343a98db91d9a34fc46f8d2b101e0b446518d190b821a644048d5b02462c1c0f284e7046a2e440c8818f1d69048e6c68b15024606440c78eb4824736e400583010fbe2c1c46f8d2b16020794273851d0a461bfc1898a5f1d220d6c23f8b91095a126415a83b3024632dc13fcde70d1a14b456c854484fb2c1c1fd853507060e145868bfa8463292c58381e507f6139c55d884307e906e62d4849a835325440dc82310352313a118cafb1366112a0dcc1a910462a74583837915fa06e40d48c4e83732bec01d849d02fe2be45b780c103720c4c73e86e3189a22dc4cf841108260f94590827f05ae0ae40ed853683732bec0bf849d15fa208c54e87e50b6a25fc0dc899f0822104c13e82d70632076c73e8b210802216c65a41b9837211fa0d4c947155624d41898b0707f60794249895106f205ec3c68e0515f629345cf83bf12f225140d48c530b3a0ae412a87e30ce608c474f83e90889167657d859d0e9625f44794ba99b3a305a479c8f315f5060e69281f5030528e66948d3f0d4a28e2549cea50cc5251e4ba885f12a2251a3cbcb07052223ec0ec879694fb315c53e4a5f960e101c7374a399b2a2a4c5954a31960e079474a49618b5e0f9a47fc8ff160924b64bf8dba86472c1c28281d90645248665b8b608a5b3c7c2ca852c923f076c2ef491b95fa22a416c8a8690ff3a44331480d95fa17fc3d58c1d1a451e1e35c8d47100620323bdce3f04b107ee3a386cf01a2032c42c86d90df22194519887f0ef61e1c5f481fa87f30fe46fe48ff89662d3a47ec9c919dd23ce2ce8de2913b097c4c5859d113a02c431c87e5187d227651986cf0bbe297c38886131849205e3f28a4e835328e455d8d710351203663b84a88da711544a886d3101a11544a886d31612205c6fe480d8ee233e23e3cb611291116e64c845b123d198e29d8d08899f2034692892c877725e468b85fd0a7e112448d816b1242133c28887430dbe2a1a173c18f161a0c7c00082e719a637f21d9c3b3077639fa216ca9b059215fa0bdc29702fe247c0bd854f07fa17421bec6e3156225d407d8a4b108636c4764842d1c3d0c0e3b682b9056a0df4331860712f22a1c40e83028f2f373c2af44218dc636c42108b328e4b2d8469f8afb1a561d4c6ce8b2a8e07215c145466d8f1632da319cbf90953149c25445f58c72384222dc99f0cd9108607d842c877f18e41df43ff88b62c1208eccb71a563674675811c83c307840f183ef1d190f4635c87c086f30de458281cb15990de657e860718022c1c55784a6823b32dc392811d06f10c2e5838a8d0ec90c0e55887971bd90a2e5438dd6842308445808cf284230c0c10883ff03df2bdc582831307a22bec3ec8b0112aa17b454e88110b921b3c44e8c49082a262c36c86f90f8e07bc5268dff1492290c19c8a31061617d46e641ef95ee2c044aa8a9d113a2c1418983d115f620444c585ed082a1b3c62486d90df21df41458afd175217244b087d903de2c141898af7160217b424f89ad131e38c20f7c30b03de253447e8c3687ff0c0c1e88b0118cd0a2e5808afb0c660a2a1e8cb43160908465558af7160208444358dc084230c0c7268afb15ee2c044aa8a4b108625d42f687d90cb207bc18184fb1c9a2bec57b8b0112aa292c42189750bda1f6432c86bf07a107be15a81d9160a2c0457b89550c260ffc3ab862d145607bc05e88f304222a743a88a130b9e1c0c44e86d908422b5c27743d195f6292c5808af712aa2a743a88a13113a1b641e88a648d7f2c0457b89550bda258454e88110b921d443678a13113a262c47f86d90df21df461b886104b2253435f4e4d96862c12181cb0516022bdc4aa89790c5a2e9c6f4830315ee2c145d381d91cfa0b846c18e4c86072bec1b5830309260fec6808dff1c0a2e7c6134e4d95ee2c042f68b9d12d2267c71846cd8db2284c3a386cc9c93072c50c8b049c772f8401546c78dbe1b1a261c8d50dfa130a6d4c84104f5360e15c8db29a83200c6a0447195f62bdc6f484790b3211c26a0c5270f4231dc2544a95960e1dc43bc43f587ea2a544f8472395ee18b44bc8ab90dc622a43f28de91b4a280c2d487231a81))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c98e0d052227841b082b907750c9658284b313e6002c4cc8a8d06260de41928ce51c0e09742dd8cfd13c227944f4857912f21d2c2a543738b3225b21acc6b90d1a333c666869d0d3e352c34d847701c620dc0fc854b09e10c367528d2503ea200c319425d933227ac2dd41e39496016c57d800b0b6a11cc27d81e283db13ec22a8d4908a1078e22a845083c3332c4ba8afb197e28042f789ef12f6195c41e8d1104f5074e2fe8621121105ee4bf85b517022ba441c817a839321ac6de417b950e0c32091ca4d0c49016e582817f093a04e40058a8d0246161c409817b03da002c5828999016a0c4c0bf849d00760a5c1e5800b06a60d9470a8b7f06922dec178805b09922d22091cb0502fe127401d829706f207b405880b50c7202dc2da897f024625a45038c1107de0d6c5268a410f76074c0f18d1b15f9048e0f680b112fe0de42da80b70c7202d4582817f093a00ec14b8139001626645258009039207b40588639160a05fc00581a50246138c5ce41c995fa072423f84e304ba0ae43f18b9103b6078421a885f1282125a12ec3cb0076292c058825d001600244cc897f0b6a18e4546817f052e2c8c0ae835912fe21743b343599cce2cd402d82f116922d2c1b989c884ef132440c8879151a1b3c1fc881f099209dc61d88a51316221c4e48e8883c71f946ee86d709361e4c39e41c98b6a21ac18b8e6503c620e414181c905720c3430b4123949626643f28aaf13c6048a0f6cb05001607b422581a515f905ee582845b02f62bf212ec84d094a217c45d8bb282732c140058b0107322bec01d849d02fe2be409c84150b0e204c0d2805b15fa112c31c85d100d21b442a38358827304e45808ce900150726525886b062e10c40f182830572320c6ee413992fe16d412e8b0507322bec24e803b15f203040bf829700162c0454881ed09c629b405880b50c722e741ad8b8b10d60c5c52680390272359c0e48bb305e20ae45908ddc84bb0e6457d800b16020974582817f093a07b4271847f10d617d212ec25d00162c044d189a105161dc4584425d8aba114c1458ccb04b909b6005899915221b3c1ec837913161154582831309660c945678cf5081210fc2218191161a17440f1826504da266454886cf0db22c8450986f91036093c3bd814512c109b612f8c53057208ec74f860912f209b4420843a84db2a442c6825918ae31642f283e280e30794582831300160de41368b21173e0bc45268c7f0d8a1e3c208841309c20f0458685d100e11056582817f09c6237a200c18f06f20c4c6ff83fb0016345c15c86d305ca1744148836085cb124c18982e506020d2c36243e9976218ca1eac98b04be06ac18d43999602002c22a885701f60d1e75b8258861b10c452b8ddc8603019c17282dc83db2c140bf84e303d90a6e3018bb8850f2c1c0f585cf03ca37bc00b88f8809301243ff4251960e2c141fd8bfb0a6a0e0c5864231960a094442f823084ff2bec6958d26846b097c4c58ec28433379c2a2852c8017002c58241258e9604920e1c5ff0f5106a66c68afd0e4a146a0cecd791ce9002e0058e4106da0de4583819d0822104c0d4821915fa08d465b8b611a7e38cc58585d108962bec3a98d2b1b3a36343928d7d1b722c5436781e5080e0fec2ca8f1f1e1a267c7668ea5149616d469b82870c262c340e182f50c1209fc74886630aee1d2c61a844e850f2c1c0ce84110826086457e81e5185909fe29f8983121e238c45e4235985e2c9a10ccb07033a101c23a41a986f206a4583819d0822104c2e88afd0896086420383fb1e1a002c7208db906f234fc69582d115f61d4c7438a1d16163a3c1b68d5b1602165478f8ecd0dea08d4752866283532c1c0ce840708e90676583800b033a06a457e81e509ce09fc14389791576297c4218a4b1a6e37e42da82530dbe332c458879711f602d431c838315022c346878ddc850f0c4c0f283cb016207ac15a8ad5051a262474f829b13da184c58682e3068e0d1401e8ad084ff067458381e509ce2aec52f8a4b108625d40f28d371bf21b7c4f889011996180a128cb07092608c4248853510d60e0c1c28cbc835306745558a5f08e906760ce81a911be2bea0d4c1a906f206745808e8f001639046dc8ecd11be08641288b07033a0c4c5fd8191192e10dc2498e0500162c041ac82e5197a09944218857083a18546fc86d90dbe0e6464042518d9e2a7411a8f0d062609442598ce501fa381c4e88dcd13d627944f489751d92152a128c5950dea0db46dc8d3f11be34ac1688d19143a2c2c6ad8f1f1d4a198a11acb01153a0de469582d11a322bf43a98d3f162a321c6ce86991b42368c71c8cb719461f4405882b50bda20443ec8d5704be060457642199b1a0c0457e42178fca2e946ac4209976214b20fdcc61035f165446141a986f22c040ce8313160e11d42598e0719ca1b3c46f8dbf0352076458341a98522113c15c81a9177626045288a45113e1f4c3ed8dca8353293c4ba8b01130e103c55b8567042e228445a419d960e0de40ce8afb007612740bf8b6f0352067457d8b071b7e07b20d4cafd03ca112c1438b91057206a20ceca4b16021bd47528e8f001639041b68db906f234fc0fd8afd0f1632dc7198ed9033a356c4038de70b6a086454e8f0d160e07946c689751d9a210c6428e6504fe2e7411a87250572) (q (ReplayFast.packedGroup 6 0x26a4164832081772bfc583855715ee29dc4f98b0509262ab41898ac7158a0c2c0ed8a6b0f061db43bf8a1919622bf457d82b505ea1d5c70280bb19550bd631682610afa19bc343866b177a196a173caf701a2296a169cb0715ee29dc582849315fe27cc0e582e515ee18b44bc8de9160e2c141898afb0fb211542168e2f04be0b4a172caf70c5a25e46f48b0505c20ae46d9825f05a72c1c556899919610ab657b862d12f237a458382ad155a2c14189830b13321e0c3bf877d0f0214cc5638ac505a61b34546899915ee18b44bc8de905922ab4582831307be2e5c6e98859146e28b4130827514f10b4e57d8e7d05c225a467182b91962118a156cb01160e2bfc10882ad160e2ab44188998855b2bf42ab8177110a2bea0fdcf0d1caa390c4cb8bf914761e8475688d7147a38dc65781fb06ad09fe0058afe83c72b646c986b91a8e200c3e281e284f3379c0dc427796e22e6c6c9426f8dfe3492136c6ff1015097625b82d2846b34fc13f41a998de18ac0d441b990ea28ec4cb87a117f23ab40dc4225960a0d6c3c783190b9d06e646b81b883d307a46b883f483f32c1420985f883d703f450541b9876235841cf81b883c7149c5fc882919a206e665781b883c31ac429883568373230c0d4cc6106ad05ce29d8d5b08ea34ca09ccd3b0dfe1e82099c54b04f62752095cbe5160d03e64db84c080f3358403c40e79aba20f475540bf925202fc41586fb150d02fe5588a59125220ac3f289bd102e38f45ee8a8680f30ed42ca4071970a2c1202dca4b017d01664cb87b903e9012637e86fb072d00f6582848d09561e3200dc98b1a2e15e415c865280331a44184400b9556002c556805b02722c1400c81e306260de44cc801b016201240f589891632173c309818f161a0a941e282e306220bfc5a68cc914262bec4bc8901136a19dc11a401b801604ac546801903ca2ab402d8afb08aa04e458286cf03c60c4c4bc801b093e249c67e803d0256002c02d8afb13322c1409c81e30032006c24f8993151a16ec4bc81e5155a0de422a86cf04ca02d417a8609089214fc48089dd150e253412c89e913ce144403885af0e8205ac38c403d81ce00f45868303172100f6582801903ca2c3401e800f185900f609c8b0500b6078c00c812b0036126424681e5161a2e4415b82ad05720c4c2b6800b15f6266424f8993151a1b3c49382f106f211541e585cf04ae389c62281a90012135c26e827715c600f459f80710dfa01e404183a1075e16fc11280590266378411f403d960a078c1898019025604e402d801b03ca002c57d849f151a1b3c49382f10796309423c803d06a60d12073c2f115f60004208806705fe094c13d894d04b21d2c07c8abe80f3107c1cb4071801225e44cc8a8d155a2bec62983bb1a2e37443ed8ac50bfa210423c80e714f9006e0058aad160a0c4c57d83cb02e6002c4cc8aad160a0c4c4c78cb112f22a340f28afb08aa0f2c13280b500f20bd400d8609089214fc5438259129a1444038816b0c1e1a5412f80db054a16320b9c17308220b8c033885305fe1e341a5825300361b120b9cb05161a05ca0d4cb0500162a344cc83cb15f605cc2dd8a0f141a1b3c49382f1091a126424f81e50626389c62284f7001226545888277068a09bc01e843308f105ce0058999160a0c4c3c7847f149a173c00480310ffe09dc1a883408257006409c8b0503c60c4c1fd8bfb0322063c1e28c9703ca002c556805b15f604ac27f81e313e6002c55689991962016c57d8b050032124c18983fb1c0a2fec64b8c85080104ae0c8818f078a0fec0058b0d05ce0b9200cc1a515fa1e2c00c8f1f001605cc6dc83791a7e016c69582d115f61d4c7438d331ab632dc0d487df1332165454681e30dfe2c14766830b155a1dc4658801b1c822a840dc8493093e3c3467e830d1b3e04aa0dccdb906f234fc02d8d2b05a22bec3a98e871a66356c65b81a900160c2c3b8801b1c822a844cc8019155a32c478f813903c605cc3ef8595160a0c4c37f83cb1d9a2c946a5812b061a3c345828afb00160c2c3b8801b08aa0c4c1e58cc106e206e2095cafb003639044bc8aad035226643678d8d15fa11543a98d2b1a7e1ae43468a4b01f6210c23283630372328c6e889b90fb204aa0dcc9790b6a292c4218ccb1161006e0fb8dfc8033016c57d81e306f22c1418984b319ea0c9420485d113e6002c4cc86cf151a0c2c556897903b6006424f892704ba11bc2dd8cfd16c627844f481b904f50066582813900b62bec0f183131b720de469f8d2b05a21d4c7438d331ab632dc0d484b319ea0c94204800b13320a1418581db1d4a27cc56382771c822a845628771155a174478681730fbe1b3c54684550dfe0f2c7668acf164a184c1cc8a2d03c2349440181f50a4e2fe44ef81f90032006c5a341f986f2002c6dc8b0500b62bec22a8a8d0d9e266409c81e315fa0c94556877113e609dc72083cb06262c945678613096633d420485d103b60e6451681e112f207e41bc8b0506262b3c3098ea512f2002c55689f315fa1bfc57d8ecd108211244da860904da08ec74882b90f42314c756827883f3315c54385af03f20ae43fd41f99bb605741f384f103f2262a13cc27911ad07864bc8cb70352363457e8afb0ea634ac69f835919461f640f0439986f22c140f18313159e184c4f9805b15f6) (ReplayFast.packedGroup 6 0x2c146dc8313194221640af868d1b1a1b8c55c8ba317fe0b3c4308e45188234e20afcaf712f237a442c8db91a561a3c65087f50f5e271c65b86ad1ab6203c7208e9115f61d4c580814f1a7e37d443a8aa11e1a1abc1c9853b15562bfc05d8b050d9e1f640ec802b0626351c35c87c510063b340f28aad13322a3422a8c21059216ec4e681bd129a263c0af41e59d2a14b20a7cf0d15ee203c7208d2b0d1e32843fa87af138e32dc35686af1b72356c1c98aff195202ec57d8b050d9e1d4c3ec83130976062c4778a29195a1e3c4cf872308f22c542cc8b9710b216ec75287890d9a053a019caf712f2386a015c0bb160a2bdc015803315fe05fc5a18c891ae618bc15c8902834b0ae461f8afc806700cc015817704222bfa019c02b01762c145a18ca1005602ec0bb8d3f0b823a5c78f8d29160a0c4c3fa8af7196e1a3c3168aab15fe36e464d8c9903ca0a645ce8e7d05c212b4786899f19c60ae41d985950cfe3b346d98d8d161611a412f8e451472356c55d8a6703e621447528033034a2bdc54d88710e2506967208e150cc60dc43d88e90805700ac57f418381a6034457b860f1b2d06060668e0082bf2bec57b8e45169a1d1c4208e7a82672c14189878d1ae23414722402b95f602ec5828af7005618b44bc8de903022bdc015862d12f237a40af8afb0d9e04cc3ec80bb160a0c4c0958183093e11e42c8859910b216ec3e687850f123874366825f102a25343638258830702ec099815f15ee00ac31689791bd22c140ec8aab1d2a044c6508d2b19522bec3a9835d0fea271c404872317063634752831302563c344078e410d5e20043478cb70d9e1f6423f878f0976341469f8391029e03342cc8aed1c5e07c429086fb0dfa0bc44988b5283032c041088a9d06d60f3432a414f9e3e1654582857704be0f94766887e8227141457d86cf03b22bdc3ec8b050c2606440c785ef078a214442c8c0b15762d341328e4510821b643a386cd100a1df44d7402b81762bdc57d87d903de2bdc407815f15f61b3c09987d901762c140c0849f08f200fc2c885990306044c55d8851017a00aa089c0bb03b22c14089841108262f8401585cf0ed21e6457e86090dc637ea089cb05062602ec2b6855311f6311468283831c8a09ac0d2826904f602ec47d8383034a07645828a351672083c60681b10f360f6c1e182e9070e053c089825a84f709ec57e86e30a9217da0c0c0bb0a0a057c0998b0503022aec30a8ab910a210442098afd03222c9a0f7cb0103de17b44aa862d022d06c658284b7062630342c083c30689069671d8eb483070644237818f12b1060605d8b050626263c57b8afb0fb2060423f878f0822104c5268d0503062c1405d841308222f845938afd0dc620320c1ce4515da315437d86fd15fa1b8c5d18dac83032c1405d850503b206440c783c518161da423a8afc82db28ec0c1412b960a0fec0388dcf0255057e56280bb14de29840998b050626057c0b680bb160a0c4c0998a6114de2b140af898f15f6115457b880f155a1b3c3ec81a5050a2bdc57d87d902661b3c4078455034a2ab405d8b050626263c0c080cb01a22ffc68281b115fa1e3c20887691619060605d8b050626263c57d845515ee203c5378aad0d9e04cc3ec82ad158a2b1c5568b0506262bdc3b482750c2606042f7827a83032c14189898f15ee06440c78b0d0b9e0f14171885305fe06043c642ad95fa1eac3718ba31406130c68a4285859218b44bc8de9050a25e457b862d05922bec36787d9160a03341ef847103161bca142c8591c8a2d3436c8ce30e8e210446a880518a105b6108872914b9057e57d8455155a1b3c57b87d9160a127c2dd8479141a283c2c8859910b219843e4816d02be108c41f856084eb11fc4c480bd0b9d069605d8505158a2b1c5568b0506262bdc1fd849300e2323c21b8a770b3606440c78d05078a09ec0d2807b0d7632c42f3825e834b2c141898071031e064421b8c8f09260fec57b8cbd18120bfc0c0c34b169a147c1a141338176076457b8afb0fb22c14189899f14da23bc10886cf1ae223ec1c283831c4e2c3423f8e0908f22f6c01f859110c22e8c57e8a350266387412986030efa20ec46d816b8d9a183a099cafb15ee178458284b701761b3c0ec8e1d04a61e143be883b145618fc3668dc70b020bc45b940bb960e26641428b0701762a344cc8aff155a2c141898af7061606945638ac503b61dbc3c1877f0f022bf409980bb034a2bf41858b07155a26645468a9503b62c1457f8a1915f60ad43c0877d0efe1e0c5628ac713322ab457b86cd02d6184c4a6818111261b04000884117c2310c5a6851f07ee109c2cc892f0a9505ae57d86cd0ede2b145638999155a2bdc2f782ad15ee17bc57d86cd151a2664556851f139a274413a8a2d05a605ac35186a108ad0b4e12f8a83102a31c473d42ad84f60fdc2138591126224bc5a98da918ad04ce156862d12f212e40c584bb15f61e3c6568ddf0b7633f4099851f10822cda13dcaf71af224ec49c884104f62d0205dcb0705ea2bfc58380bb1556072c4f98b0506260b4c17289991cfa338a169cb07158e2bdc05d862d12f237a41648a7713e62c142498aad06262bec3ec84c51c5e0b4c63188d5129a32c44208d4304bd0b4e57d855701762aac5258b9f05a50bd672b899881772c1c05d8e5715ee))) (q (q (ReplayFast.packedGroup 6 0x2bea0b0cbdf15f9044e108809482232c140b08cb71db225fc5828e551d9a06046bb81d901661abc2da82ed15fa36347698573097228c46958f1f1d4a0a7408885951b7a11b456d8d371292335c4358e410522094464f83430d6e00fc7868d6f022505860b0809500160a440418e03196e2d8469f8e331aee366c2828e551d9a28c478f85950ae6308c752861d126a11d47208d8d1b7208c44a487b71ab6321c7868c9f02d9058657e82ec812b00ac0bc4025874e00940298af0812721d46c981611add01360328229009a024c04a82c282731e84011813886f337346828b1e86e7267c2038a4b19c50dbe3098c5315f50dae2da8d0114ae344a1acccc707b2127c14f43538572113a127c24f0f862bf21a8c8591316097c36c8c3886972bec3ab834a869b1a1c2fe88da86972e8462943478d922bea1a2c02b15f61d4c57b8d2b1aee0d342b98b6a834b38840d28282868718b457b432d9bca1b0c67b43258572113a0e7c1cf1bdd067e2db819e864329342a9431190d629344468cad19150c3650f8aec82d7031c0b5430b911e226c44c85f10f461ec2184cafd0a4a0be4240419b90b22bdc504819b14450c0e065805885eb2c1c723886285cf0c4c24e836e85cb21945dc42ad846a35ba107c5731aee36e43c58d5b196e083c5b8411195fa15cc6c68d771db202cc7698110850b18e41b041d587a21e1a0bdcafd031e1d840ea8017001e35ac5c882b90b6a292c1728285093627ec4fe825304d2332c0bd831305590b96583818f0ec225fc14881d505ca2c1c134886710d21142172c55f172218e415c82c885a7005c0078db91ad61f1c64342cf801635dc57e8761196e3b640598ed31b72356a164ca4b0b6a26643f588b306c50ab6259840a8533180c2fd4285831e0842097cb01122604bc2e5427b85e2021a13acb0715163012130cccb02f5084657d849d109106060c0802a841f140c53a420593321dda101c9d7168a095a0f9cb050f1a102402e41f1853a34fc3a98ba883df02c46344111853a04420f6c85f12a226ca0f4c1cb1049079671c83aa837b07545f6419f9aee2efc3af835e820b35dc76c80b316c2366c69f8afb1a561d4c6ce8bf281b721241f7406180fa041406d403595f60a8401d849d1092018401a819e83630ae41b0418180162bfa0b5cb0115ee25540afc0d101a61c22099c6df1771045e57b87b10ea2097c32f88bf152d01660c08af6807f2614173402b80b200fc2a88b05007e2bfc1088a29007e2bfc1088b0115ee17b44aa85c9122a00ac52584fb160a210c23a8afd1a060a94147811715f6216420786bf136100fe57b862d026600ac52584fb007e25d44218b0515ee2bfc0bf8b431ae637a415c8ae91cca17ec6d98867173a180c2bd4133960e0c2c01584fb18ae219c6de41159c8206e201fc03f15ee18b205dcaf70c59016657b862c807f2bec01f8b07155a00ac52584fb12ea210c1858c570efa219c3668162807f2bec05d8aff15f6016401581ed007e04aa05dcafd0229016657f8afb00562bdc3ec8a4b09f625d4421811515fa01642f68955175e215c32c80bb08aa0d1a05dc1d912ea2c1457b8e951a6e103c3df84451042153202ccaf715f62bfc0158b0500b22e8c23a87b5146101660158e5515ee2bec57f880f1c8232843fa8d2b06ba271c3a980bb1a7e1a644048db91ab6327c3578cd71d2213ec58a8e431476200c02c8ca50591016678681d9160a3a5469b8ea500b23b340f241158056292c27d897510862bdc55c8ba317fe21846d7886702c502ee57b8afb0fb22bfc4078e410b2a3c340ec87530056292c65087f51a560d744e386af12ea210c72a8b05031628a478f84751a6e2bf448e82b31b72340c2518d5b041e335c64f81311d9a3a9405d8aad08aa04546e840bb9b7232841ae8e55160a2bdc05d8de91b6a044e465816c81772c9c05e84111d6900fe582853507060fec525884310d60c640f4402b99421fd45828af7062602ec0158aff1b72076401f817f12e20a3c5a18c8905c23c7c65b862f05721a3c55582af1b661f84108829919322e7464d848f1e1a267c68283b31d9a0e6c2ca872312f2240c7488d8d123a11a47228a391ab62ab40f98ea50eb23904331403f95ee18b401f802b15ee2554196403f82662c0457b8afb0fb202ec5828aff00560c4c407803f05de04ac64b807113322a345968191031e10143c183c515fa174c74e834b181100fe01f80bb160a2bfc0998aab16021da40a781d91ae217f4253403f960204cc57b8afb0fb202ec5828aff06262aac3b4803f15da1d2c309837304e900fe05d8afb160a1b3c57b87d900560c4c42c803f155a26645468b2d1ba616ec4e687830efa09844c7820502d500fe05d8aff15560ad4582825d0ed225e457b880f15f61b3c3ec81d900560c4c089899f114628d41c18b671c4e2c3425684a3145638245f880f101ca160423c83f1007e0e1c0d84113960a02ec57f81d915563a543b482b50626044c2518a2b017a03bc10185cf183635c46208552829f2bfc5c9413395ee25e46f48b0115fe02ec0ec8b05062604cc4bc8af715f61f6405d8b050626032c0668aed1b6607c42cc86130dfa1f8c3f687270e5a2184290856d11ca2f4a099c14f07f6124c09589f3133204ca0a7cb0115ee25e46f4814f1a7e2aac57f868f196e2bec3a98d2b0176) (ReplayFast.packedGroup 6 0xd744a48bbf19ae2b6c14482930576210c4ba8e55017a173c6dc8af5190e015c2928b0f040213ba02bc5cf1d4a16547668f1f02062aec6b8805702a22c04747861d0dea09e2081cf1f14762bf42e78a351d4a327c76689010f66182432986e50a4609141bd820103fa3494605884f0ff20f145808e8f0dea06e2040cb05006e02540ec8afd15b60a940148e4903162bdc316884312ea266407d8aad1452020405e85cf06b629344ff8a090356132c4f8852f1c46040c08786df137e04b44bd4081805200dc04a8b0514c500de0278b01006e2c140148bc705220764058855f089e1e2c30982b915fa1bc4039c7cf1b89013e582802900160a440ec80b10a0a020c355855f031e064458683c50b9e0f2c1f782e310a602041d680730bad00de582802916862bea014c02910d2098c05380a902c216d44bf804f03b201640b68afd0a4a06040a98b05022200dc15c811505c2063c3098afb19da168c5808dd714ce292c7304037854e21a413185250b6a101c0ec897f02ba19e401b83ef16fa063c10882250dfa048a01bc969007a2bec5bc86fd0c4a2a3c526832114a2389c64b8cf500ce0be467684f91d462c04283894503fe0464138820e805306040b68afd0b6a2c1402c8407009e07644bf8029006e336c1c18b0d022a19e4301825908e607241904037809e05b457e8b050222016401481810b6a101c0ec897f160200dc0c78157188604540608679039238243018396806f2c04027816102da2bf4582811100b200a401b818115f616d44bf81d90a4a0fbc114882f12aa081c0c88b0d0002019c12c84030462047c304875a823f0ae40ec8afd0a4a101c03382f9007a0a9c1488ae7061207b40018121023e1a04258813f058e3622118c5b512fe180c33c4207880e00f41538afd0a4a16d414881d912fe04542a983210cf212c424d86090dca08fc1268c9103da1744103825684530444014818112fe251466586030bf608a4288420f8ca60c6a103c031159107b6292840700ce0be475185bf040e337a01bc407058a2e2a014cb0500b2101c134824104d22c1402c840717160444134897f009e076402c816d15fa14940c08b05080e0a441078353016e174467680671602100c75183ef03da0be41288a8b05721b0c37d89a315fa18243298ae70902169c103803714de397c60f802904620cf2128c2290a21083e36181610df604444d182690b6a25fc02781d900b205b457e85250302054c582815d0cfa094433e867902ba1b0c37d89a304d2149420381d903222c346768067160213e42018ea315160fbc27e82f9007a083c580868912aa193c324864d09a21a0a107c20f0ca609c40ff425184a2101c1f78acf1c120c842498bb5182a33c41ea4251960233b40088c2c84832e2c57d423186820bc4649422992fe19a43ad420f89361d144198c15131507fe1488361051a0adc5b68c911661060602781610b6a2c1414881d90c7218dc31a85df0abe0d4c57d8b0d00022b0c12c416d809e0a440ec8111160a1f9430089290c7218dc2ef855f15f62c3405c893282c3013c0ec811112fe2c140c58acd15fa05840b681130c0e19e20b6c97f03b22b3457e85ab02da1dd43b98a6f199630c40d0416d83b2062c4bf8acd15fa058455880f995fa181c07c416185722e4202cc0590221045615c8b90822718e40d040599a9201642d5884312fe292c57488b9114e2a1c665812919dd01665568843133225fc2da8b4d117221645438b8c809f04444bf8b0515ee02546a48999108603ec556818b14520584582809502222bdc514818b03b218b44bf83fb09aa138426d8113022a032c00185ab0d1227042c2868115fa054430484b915b6090457d82a503fe0164417804e82c30d6c52687b31aca28240d5860f0a5e18b44bf85ab0d02180c36f8258822b28a45568843133225fc525852e82270764556884313322bdc316897f179e2554569860d158e2b1410487e705062bec1528cfb0bd20c441b14111996e3b645828ecd02222c047478113030235dc0ec80b30d5e165408a899f080e104420983fb1e3e3c340b68af7194218b43478955055e1bd462d8d9b1c8220040b08b0112aa18b44bf89c1079234bc384416195fa36342b984b9129234ac5df86b71ade3a9433141158b2a044c0ec8b0502223a3c5808db9022a39040b08acd17be2bf2104c2b90566161467f8afd112e28120b6c2910ba222b45ef8afc82c332dc76c81811aee02cc35784c71d9a2bdc650868f0dea2b4c1578a2910aa25cc6cd8f1f1e1a239c6ad8ea50cc504560ec8b0110be39b456981a115ed044e58281d902c2044c292840709de141c0888b010a3203f442b811515f637ac642809503b2045457d8a4b0a4a262c0b682b91722184c00d857913f6129a0b6ca4b0b6a25fc561873d14ae2a1c4fe8304822b281c6de41139496165478f8cb716c234fc7198095001635dc6cd81111d1e2c045828e551d9a36e43db8d5b022605fc3098afb1a562e7c0f88e431d4a321449a86f50a7a232c08a4113996e2d8469f8e33012a002c6bb8d9b1b72356c3db81111602215c52581610ae60a440ec85b51d1e25fc5828e551d9a2e442af82b9016e18e42e7815d0cf205b40898e2d14ae126c6c68d6d11961b9410782d31c82342c51d82090c062532104cc751a3a1e846d385931e1a08220b6c05b1716)) (q (ReplayFast.packedGroup 6 0x1d4c57d828f10c6141c1e58c4700a6311c03f81cc80132924004406b809e2c04005875315f60a3c0ec83cb02b9013e0058b010ea62bec6a88b0502fe01ac59d8c2907060e1402783c50ba2065c0cc831f0f2a0d943c7406b9aa21d4c57d828f160a052403582f50ba20524165406b960e2c140bf806d00d6218c5eb819908fd05260ec8149160d05765808505010614241d3807f00a7014c0df4157821e2e1a0a4c1db03960524390415394fe2c1a0a4cab115f904e614882b3050a24f209acc2908260522099cb07025628c47868f1f152504be0dd875315f504a605a80288247184c2af41179aee04e2081c15f16022bec2e48911081e34f436a8d05135a26ac2e2410192f216a4303868481432c0404b8afb002a2bdc0b5895501422c1c54589991022262c0808aa907fa124c4f986130f1a292c68287510b32339c1b14101812e2bec57b8b0101422c1c545881102d626645568955002a045c0918af7025e18b457b809715f61f5c580816b0142300c5838999151620445628ac7022e262c0ed89550002040c08085e315f604a407d8b068253096436f8ec882032bdc58085c917860ce428f8129020104be04b8afb160205ac0508b07155a266457b8a8b1022255400a8ad710b22d5c24f8d050db207cc2ad412395da2b5c42c8b57093e341436c81f30ab5045e0008613129a0de4466410395fe062c31682a5143e0692050cea50142025c57d875314962bfc766802b1aee34ac1688ca106ba271c6cd8db91ab60c9c00880150b9e1bfc0978103133203f44788c8f1a7e3c3434c8c170fbe030c0404103802200542e7809715fe36e452580a1025e1bfc08b8011002a173c04b8afb0daa0284525816b15ee2c045628ac71516381c64784f515da1f5c08182fd0245045e57d86d515fe3b340ec816b15ee2c044788e07191e373408b800104aa08e46138af715f603343a58cf10e660cb4179411782662bb457b8afb0fae00ac6bb8d2b05a232841ae89c71b3636e46ad83270ea62bfc4788d3f0d32305c3ef86d5160237347868e0712aa05ac00081170e960bcc09886c31bca35e412c858f1c822a840408afb15ee2e64152895500561d2c17980c10d8635e409885f3193a2bdc6bc89550be6379412c85a513fa27ac470856e822f045c580413382d62c044ba892a82632bdc344412f96022bdc4aa816b15f60004259812f158a2b1c4cc8a6f1a0a391470585991af2048c35387d70f4d04be58086f51d1e00ac6bb8d2b05a232841ae89c71b36356c1938afb0ea612ec69f8699182e1f7c6f386ff0966030c6c989971d9a2fe41d88f1f03b2004400a85cf15ee255404080791e1a235c2808ead09de04bc0158d771a56328457d87531a7e1a6423a8b2e825f351c7208975108630f465f8df918b604d4099412393322c0408188451412283450785428207019c4cc8b011516004400a85cf15ee255418082dd05e22d2c749856a819f2bb4152830d0193360c14140c39aee2b6423a8b2e8143292c57f8ecd005635dc04b8d2b05a232841ae89c71b3636e46ad8327002200542e786ff000234045568ab91e1a2bf46c6857312923a9464387df018612cc25d80a0818700ac6bb8d2b05a232841ae89c71b36356c1938ab91b1a252457e8573190e1f7c57d816b15ee2c0430a85071022262c6808f0d155a3b3437f86d5197e030c5598aa515ee03f44f28dcd09ea188c35485990d8635e40ce8259111e37942f18273036e341a061c8f10143020426f8d4e812f2bfc034c011002a010458385cf002e00545c5404182ae2bfc0908f0d02fe36e45638ac50022005400582971aee048c5808e8f026215cc3b08d030396153c0208ecd196e34fc5b082e1020604541978d9b064e0adc6ad815300d22bfc091809715fe04c40e5817f0ec20a5c08a8103000212f43cf85af12f219e204bcab11602004400a88e90b9e2e72034cd8d1292321c3ef815d082201a46088f1f0b2a025c6538b0110462a2c4bc8765025e2ab46598174812f390446e849d007632545508875078e0f4c06480cf01861b1404d8097048e33345a887bd0142171c75c86b91a8e1bb41f4415d95fe005c00a8b8a82af2bfc64a8a4d133225a40008ce302ae392423a8afc82af2ab44cc8af70c5a25e46f48e450b5236cc48d82b903960b820aacaff051e2ab44cc817f11d2076c170810314560ae44bc8ce3196204b20a9c017002a2f540348b8a8263048c5808a8b00022bf45588153133e1044034842f17aa247c09884bc82a72bfc00b8015171504c643489b2825b240c6b1412382462bfc00b80151715048e008801500d23044091842115f9048e57f817f166a0a5c3b081cb020604544bc885f059104861fe8a52823f003400a8dc28233349478f85951a8104464178afb016a127401d821107de0cfc2e8806908fd043e31c855e820718e42af40578c72157a014c03700ae2ae458280950316210c0818037160a025401484110826285a081c103021e28a466c410f9b621b6c3708e62820729341ad4057960a00dc04a81d915fa2b6c57b862d00520aec421897500ae21ac18c83ef1cea173c0988155160207f41228d7116a9015e01b8029160a025402b8a6281032c0474786f50431015e01b8b05012a062c57b81d90c5a22bc720808119421fd40158d7701661abc7698afd0ae636340148e491a56) (ReplayFast.packedGroup 6 0x36f2032cad315ed006e2598313080e23c44b88afb13d627ec4fe89f90dca1b6437186df15fa149400d84b30626323a00dc08710362a1c410881b03b225e400d8979081e23644a18a6f011d006e48685fd0c06253400d404992f2022a01bc049006d017e68f82608093099414881d90176001c09182b90b6a2c0423981250b6a187c6408a67051616d42b84007816a00dc13883130ada0c4c05b80b50b9e09c44cc800703b2035461686390176002c02484930a0204ec560848913b20884032805f014a056a024cb010572314c5458e09125a13d2003c1d904e203546168269062602dc05a85cf0c722c0405d82b917821bf4741899900e238240048a8b000e2c046e68a8b1bd60ae406d400780920964060870110361e6c04386e5141a283c24d85a915ae059c4ed8953082e1a4400340db990a25e43018e2881ab02ec18980b7016a173c13886390002019c06a894d133201c470480ed16022a2c6f58001129a37345e082b905e2021c4e5870112f22c04545800901b6283c5068b010aea0d54659801902ce001a076caad19a5035605b80b50b9e09c406a8a4d06b5035606a80bb057204945808493093e321456b40db958a29bc2ec8cb281ab02dc05a85cf04e2161a05dc1d915f6177c0bf84e3016a08445c540ab86c22e440c785d0812325e457b862d17c5023e2d48979011e300c2d480cd019625e430486070c0608f415c82b501220acc15a82b914da2b1c56281cb0b5225e414880ab0c7209c405b80b51246376c2e78029024e161c1f380bb1516253440d8493169502ee20a8afa8157157c2ef836e81232bdc3168610811f02440558af70c5a1a2446d8685163a023c3f2823c81571e2c14881cb12f2024405a807706c20ae425f867b0d36037a048c0910f162bdc7538c0316862bec5698e0b199502464bc8a8b012218e43168aff15ee072c14881e906c2043c2ef8069057216a43098afb0002269c4c680ed0cf633c45f58a87149a05bc1638710812325e440e82b90e0e2bfc0e582e115f602ac57f81cb12f2207415c82e115f6300c014861b158e2b1400180c701220c945c885bf016e063c58682f70a22173c1f780671812272450d827a81571e8c57b409192f2051440e4089893229c203fc0fd1b9901f6527837c80d72c04488869680d32bfc148895c80bb18e43168aeb15fd015e57d87531a560b4468c8d3f182e3a1434c40558182050c6d540538a0e141444481690a7100860108b0480672c041e289d280431d4c0108055063200440068afb0066247c0bf849d037628846a9844b1912145c57e8b0705722ac402e8e6b118a293426687170369008657d817f006612744248021016a014c2e840558ea62bec0bf8033093a2124010811f1866014e06d8068806700cc3a98afa80a32c045458810809f062c4cf8999133626741ad8b07097600a40068013002a09946bc896f199628fa019c02b160a06ec0bc83130066267c5ce403383762c140158179062639f45108d531aa206b457b80330396392417082b90c5a240c39f824b12d22bdc48189791c8a369455d86e50e3603fc25f403395fa354c6a881ad037600ac0bc8a210066013c0ec8052809f2ae43718b05062639f40e281c115ee204c4b484b702aa1a4c5808cdd05460572019cab9037600ac0bc80328043013c0108af707350086582875300420154028802880ab28844e2804f160e103c4ba8b8880a32bec0bf8013023d0086010804f138a288458d40218ea62bec0bf828f041a0c4c01d800b009e393c728805700a21d4c57d849d02fe08441898055009e07046a98d510e9e00841b4838f00d6141c5458b0700fa2bec19980391cb101f63628091011201f425b8c9a80fb0f4c1e38abb16da117c1238ab915f901ae1b4895715f61274189806b1046276a035c6c505e2276a02bccdd00ae2c1c0ec814906b2141c0558ab915f901463a98afb093a05fc1088313051e083402a803b053e2aec0278d531aa201440108075071e01ac3a98afb15760c4c028849d00760da41a482df03b21d4c57d817f04220b5a035cb0713322a2c4258ca680a31d4c57d817f051e0834108803b0016013c0df8cdd00fa015c583814906b2076428384ed00a2038406a8bd10ba1015e4cc8a8b06b101563a98afb0076013c14789c514420f2c44181bf04d623041e5808300160d245bf839d0ba2038402a8be70b71013e580812f0ea62bec6a98d51051e013c57b8b05005605e405d804f160a00ac097817906261d4c57d8b01138a2884556899900ae013c4cc8aad005604bc0bc8b050ea62bec4e28a2100fe25c40358e4480ff013c4cc8aad005604bc0bc8b0515ee2c043a98afb1b0225e4316876316ce141c173405795fa1b8c0b0875315f601fc0ed8b0502fe2bdc14780571455058612f88591076282c73e40bb960e076428282e1057200cc55d8ab910a22bf435a801f0176240c1c740338ea62bec5828313160e052473e89711aa627145108e4501a60584371871b15fa392405d803282c3210c3d9415d8f6631044228a15061d05264cf8b9c80af2bf42ff80d3138a183c46d405393322ab4582817f15ee0a3c4b88b431ae6015c0298e4480ff2ab4015875315f60a3c6a98d51040a23b40e5801f071e01ae0e58b0502fe2bdc1478e4900ae0b84029c2b91205013e0a4806b160e013c58080830016)))) (q (q (q (ReplayFast.packedGroup 6 0xc26741fd9b22056a080c7e5020102ae0558afe83f72bfc001879683e7122c58241ef82fe2c120afc0c702bd04860908b0483db0a440f741e99b862bfa0f1c1cb15b507860e58acc80c3018457b41cf84da35320e6c0031d6906f600581bc8393000c19141c7880e000c73741c58016071a0e0c00b17cd06fe0058ebc827b002c09e40a9801630a2053c0a9015e192c2d880a7129a0c2c5bb41bb81d632da0cfcd77033d06e66a38bfc836f181c0d58843130a27044d241ad835a0d5a005c00b005506d60158d7719421fd405941ad8fe2000c630404180822c1a028c051160d015602a8b068267000c099408180060202045c08b160d06ae5588b068257000c09541a9800606a20d2c00303f5067600181b88333000c0f14079800601e20cbc003050d06064858b0680130024583417988422c1a0bac003195d05ce2308b0682e326f4583416f90562c1a0b6c2d9160d05a6001851882cf11445834165800625ba0b0c835160d05762658b0682b72e24583415780063a520aac8b9160d053e2a08b06828b000c737414397de2c1a09dc0031c2d04be0018abc824f2ccc58340fb81f62c1a092cc7d160d03fe0018b9481f30d8c58340f18006119a076c00311f102e605c8b0681cb000c42840dd897a2c1a06dc4d3160d035e00184ee81ab10ec58340bb93422c1a05ac773160d02964cc8b06811f2a14583408793462c1a037cac7160d019e5628b0680b7000c2744059882605c2026c7a10091000e0018b0480970a4403b80b501ad012675286f51a69000e0018afd0c0e2ac4253402580c60092001c00315fd006e661890680332bdc57d8a1f0b323154712879a800f363c5a640038036001c4cc8979155a00640248e490ed22bec0148313029e383c0018613031606440c78b0d078a0b8c17f8901169a19dc3e540038ed2053c15a802904ba0c4c7248afb0a0a2bdc316804303b226245158a1f188a382407880e50526338c72280030b321d241818d0d1bbe11e44178e05010a0304246821d048e2da42df4049800e25e457b862d1bd2006c4cc8aad1962076402484b902fe35cc04a82b9062636cc0968e7d0db22e3a024c00715ee006c57d804900360102024c9790c5a37a40048999155a30843388597158a29bc4a78e0b009209644208b4d141a283c7388cb2809325e43168cef0c8e23d2020c867006d007e43380fb08a10066003801b13322ab465881d9160205ac032886b003e19d400c401f96022bdc1cd8a6f1d4e019457d8e0b1995006673e817f19c625e457b862d1c8a04b415c82e105060e5457d4007800e104420985d109c2135414888ad039e010c0ec8069089e01dc03782b7009a2d42003c291000e22b41a9801916021e2c05d801f0626016a00fcc8506a60a440ec855f0176184c6298049173e37fc4198ad6803325e400c80110081006614881d9008635540038019002601a200cc019001a01a200cc50503b2095c1e28799045e13ca003c291008635dc766857303b2008400d8f1f016218e405b80b5196e3b640598db9159a02ec69f8b611b360c9c6ad80070a0a020c3558d55003e3a9430e8aad12f2010458682570156080c00c81151d7e08b47868e411a56363402c8595133205cc0f88d9d062632c40618b2f188a1ae41378ce303ea200c6cf88c9025a2fe41c68ca319a22d7c1c58d691d5a235c5128f330c560782003c01b000e000401b400781620a440ec8acd000d01061e580830a0a005c0338033062e214c1718845075a245c485403781f61baa00cc29103b2043c3b0804312f2055c5c8855f158a2b1c5308a6d14de045449a80b7016a173c2c3849f00820a4402181d904d20064614879b1602089c48980370445010612b831f169e0004033804115f6219402580c108720964677860311ea20741a7816515ba286c115870e8097019c49a8979155a0a4402181d918522c044a8804b010a1fcc47a82f112260bfc492404b8436329c6598418806f180c1a7401992f2030409d887713a2284c5068a0f19660064047401b806e006c5808cdb070a019c57f8b0d080e12cc1ad401b80362bfa021c27f005500de01b809515fe006c06a8291160233b466d8191016e139201bca2915fd006e203808710d6006c503893715f6010c52680370036021c0254037814a035457e8407126e0254014800d016a33b401b844e81ab004c01440a58b6a1f94300849b0dba332a017c5c3005d02460ec86e50dba30641f6404b880e21ac49b8095140e2bec0148265199602e43c58afc8087006c203808710d624dc04a8291140e2bec0ec8cf5005200541328ccb01722bf465d8afb0052025405a835300b5006e043886b0036160c57d401b810e21ac203893713e6101c67280a515ae021c43584b3080e381c6298003010e21ac203898f12f2076415c87e515fa149430c804300362b1453387ed0fc627dc5218dd480371d2c043886b0966101c703801b0af1010e048839b05220a140558e5f00ce0be4206830904b60cd4021804b01b902960438979112a064a047c9790e75001e00380aa811725e407c408794520194043817f15f6184c07e840712f236f4672808f0c720d4c62989f31b9a022a047c08702fe2bec2038dbd19ca006c3458979155a184c07e8a8b184227cc5378deb1b9a382c642808b13162afc2bc89f704a5021e203835b0966) (ReplayFast.packedGroup 6 0x34640f5810503e236746f380c31b2606245fc83b101520d4c3f687e31ce20efc2948a4310da09ca035c2ed15f9014e00d80531cda2c02029caff03b22bec519829100362c0441180a312a2010c6bb8d2b05a202cc6dc81a1089e048c68c81eb0572366c6ad80530ae6092c3c5822d0456092430e8cb71b1a02f462982350b8e2b64040853913b606a4207405395fa2ae43718043089e0ae457f829115f6076409181a100362c044a883dd1466027c580895115f6141c029806b1316292c3a1409f84360304479809f01c6034c03587b118ca2a644408558815304dc2498dff1c0a345a040c0f11e1a0764766850701ae101c75280808147010c10f870f035d027e57e8ab90dc62bec51988f306a2093c0e1401b95fe0a4457d81d9008606b46aa81f315fa2c14072809f00362bfc58280e503b2101c22380ed031e0d6a00dc01b089e07ec05183fb026a0534295401b957202a40608043052207646aa8639016222a44bc86070b52116400d835083e7010c57f829103b2355458280e504562e44055818f082203b20a0c9791bd100be1898043054e14041fd814103e60f04017841b0b1108462038136841f217c4968d7e83eb07d42aa8996832f37bc0088196823735a408d420995fe05fc6164205863a025a100caff191207e404b85d083d736e40218d771a7e0cbc6cd8d5b064e1f7c05e8e2c83cb34645b082d1196e286469541b795fe04a464441af8a0e2b7c6264175947a38dc0d78174804735dc69280230f8106364fb89f51201029e695835d15f61a6405386f7190e1d4c59540a79aee029a08ecd8b1aee04740c641a981c61b2c1a841a7892a3c342ca8e370fde06a20c9c9851496210c07e8cc70326345a0c6ccb70b8e07946624181892632e208bcaff03962b6c582409394f628ec64f8ea50126045c4cb804917f206020c4c6f51b0d051e43a88aa819b3a94066413f828e04fc33c404d9d1e01320c2c083079603820c0ca3d0005052e752899682873c345fc838d026f3c7c7868595042104c60ce859482373ab43f440d59a4a07d2066c80b0ff21bd46af40c79d223a9429e40bd95fa36346cc40a79a562bec1ae8699041d015657d8d2b05a234643a98d3f0d3216dc3ea405195f60a8409b8b5c809f1b644218a131bf203f45324027908600fc601897500aa25d4028803f15fe2c14027818b1496009c3098429108616cc2f88df680ab015409f80d480ab014401f8aff160a013c0c58a4b012a009c309842900aa014401f8a4b180610a40528843030a282c509854a80ab0964670889b06ea2fd2028c03f15fe2c14027818b14960254013861302fe300c0ed8af7018e31d42d68aed0572061448c862f00a200fc21480a515fe2c14027818b1086009c57b861302fe2bb43ee85b9149631d412a82050fae14a45a68c0303b60ae448c80cd019602540c78be10812339430586b30672231c2074051930a1a24053830b19de046a027c027007e300c0ed8aff15ee01442cc8055143e03ec5798afd056a1b0468385e3009d015657b802700a2166406680cb007e300c0ed85ab0d1201543178bab18be197202ac0510b5600fc60181db004e25d406680cb15ee32342358ac3012a19443d1888f19c101464ba8051081e00fc4218180809f013c013803f0b72300c0ed8429014a210c5828af701f6215c4aa806700de0964361818500aa062415c81430899015614182a50bd22ed44138a0a80a300fc21480a51086284c36c8a4b1415013e57b886b1ce9009e01f8c0303b62bfc21480a510862c1457b8afb093a05fc16582e1143218bc15c89850c1a33fc42c80270db2282c0278826804f00fc5828c0303b600ac57d8a1905c20ae457b82cb0c5e261467f88430852183457f828f02fe12746038a73036e0014410805115fa0154013404f90d639d201fc843160a2bdc4ba895515fe07640278af7007e18b2027cafb093a2d0c644817f05c218e415c8065174e240c67f8b9d12d205244138c4b04121b6404a888f0f6100fe01f8095034e2bfc57b8955160a304c333888f017a064402785990e96173409840bd807e025457b89551826223c4ba8b050626069c57f856d08ea2bf405e8af70f4502f63d8840f02be052c2438989017a0392027caf712aa25d458288430f62103c6ba815f15fa121c072403f9496069c57f81d915ee255442b8975160a210c0c5803f0c5a00a4609800d00260054132804f145e0b54665894d0412052c36f8d73019e2c0a01fc97515ee2c1457f81d9031618b44aa8eaf1826069c447818d0cce23bc2c284110506285c152803f06061ec20d3ca130d962bfc0ec8af712aa2c141b981eb034e062c3168c1310aa388c0278622834f2c1404a831306e61d1c0658aff03b22bdc4aa8857034e18e46bc82cb0df618f408141a79d1e36e40158d77036a32846948d9b1ab60c9c5828095062634fc50986d90d961d1c37c837314962bfc0108af712aa3b342ca86f50466199c72088df034e34ac309869917f615b42db8bc51e1a3c7c752820083d71b645258a13108634dc6b881ea842320a41bb8174841f25241554025804a0e8a050c31d014108360e584b8840f00ac71a400396b6000c1da40338022005c01942058196031c354404b80962bda08fc013023e2bfa0d6c29100161aaa0bac1ad02ea20b2101c95b127d0806001866283ff)) (q (ReplayFast.packedGroup 6 0x10c6bb8011196e3b6405986af001e39046508af70d1e0abc6cd880100f615cc580801b0122141402d8383070a2f346958295177e14ec57d87531e3e165474880471d9a2bfc6dc80290dfe04ac4778f0d1a7e1e740cc401b81222c140ab4019960a2bfc0c581d912f200fc2da8b9102261612008c011160a00645e38afe80330044582801903162bfa00cc011160a00642088413142d006600d803f160214144218a4b12ea004403b8afd0582074457b847d06b634dc6b8805b036637e41c187370e5607f40b189b503ce25cc71180191a79029e1fd82108037004400d8a2f15fd006e0078e41008e1bfc0218d77036a1fdc03b8ed310022bf42b98d8d1942006c4a48bbf00d63b3400880a71e1a149c0bb8b0509760c4c0e88af71d4a04dc5fc8057007e3a4443a8997030e154c7108d37082231542bb40a7960a0fec2414077802211d423e406b8a762a84066405796023a3c43a8188809b013458040139d4a07d2008caff00f62c140078013012a0c4c03b8b0102563c340088f1f1d2200840218d771a7e392c720832f194234a46cd88010dfe16540238ecd1c9234ac02b86990a76066403580a19b722cba008c0771602004c04a8011160a0c4c20384b303920e147134077802600fa038c00f0dfe1bd403b8ecd008e390451d87a110ea1f145fc83b1009201c203bcecd008e003c7208f1f1d4a04c2008cb0515ee004400b8411039a2c04050839a80272c141538aff0f1607640588afd089e0ac415e80f701ea004c00a802908ea2c1418b84b301fe0bf41b3401395fe010c5828c730162113c07980a71b7235dc69f832f16862bec0ec81e51b36356c07582910f162bf44bc8b0d00ee037c5698013112a2c5a053cb05160200cc3c8405985220fec02c40a385d604da048c1db03a223b2038c4371e1a000e51e85950005004e75280ad03be099400a8013001a2bec0078e4106da14ec0238b051d9a0a4409180a7080e05945808e8f01461bd44aa8875028e39d40af899719960c945fc83b1012238ac6f986f100e20692053c4750f162bf2051cb0112aa057c57d86430c82191408f85c90c26244460740939d9a3a9458086f5008e003c7208e8f10ea265c5fc83b10dfe010c0988f1f13e61654786809280af06d465087af008635dc6cd8db91ab5011e5828057008d01c60b48afc80b3010c0418bed01d9015e0218d770c7218b457f8db915ee07640898c8900ad011e582804300e2011c57f80a3014e0304038804715fe028c1488b0503b22bec091835312f22a245e380d315fa362c2da8e8b102e29a43078ca300b1029e65b8929014d034e023878a818301c40238aff01462bec582835305222c0404183cb01822f1c0698afd0ed2065a069c5b5160a076409189790c0e11d47458817021a101c30788911c7903060218b05014632dc49480a79a560a746bb8afd1b1a15cc0f089490559028e5828c88813f2c14644404780e2011a02cc0431b72322447380a7196e298c69f404795ee1a3c6508979160a010c6bb803f10862c04732807b00d6011c04f8db90179011e58280431aee36dc05e8d290f5e0abc02c8cb7008e33541e282370b9d027e6948c6d0f5d01ee1768afc80e325e42da807115fa11d43f2807b15ee060c2878a4b10862ae437180fd1cb501ee0388afd125202c457f407180e224a43c5806a80e336e458280431aee02f457f807103a21e2c566892080e33284694820d0f5d01ae5828475080e074401f813b1601014e3448100803734a40bb87ae801f24d400783131609003e57f801b00a6003c4bc8aff00360a3c0ec8043160a052473e82e1143205fc43d80e50572043c6718abb0eb2084c102812d15ee2cec0f4405392d22c044a8897915fe006c14781d9160a052473e82e1143205fc67182b9021e1d644a2820110da2bdc0b588f6801f2bfc00d828f03b20034007817d00520c546b98a2b021e2c1415c81491cfa21ec671820e80372bfc00d805300d60644582406b95fe004400781d91859014e00d800f15fe0034014831515ee2c140c8806b133a01c4029406b95ee07dc6bc88ae80a72bec2cf8a3315fe0764361856508f2020431c84a080372bec57f801b15ee2c140fb806b013e062c04a83130146006c5828aff013e062c04a8313031e184c035805315ee2bec51981d900861b7c361870d11e60304069816b0a0a03940768abb0822173c03d821f049e0d3457f818f03b21e445f08609057e0d82060c25f10b220ec1838dff1a02282a051cd790146173c132858b1771028e57b8aff160a062c04a818f0c262bec2cf895b146607640768b0102d6208c05180a1161a09942bf842b1115028e1ee8b01160a2bdc0fb8d7912b62bec5198203179e259c31885e312ee25ac3eb81030a521d54589409f80d6014c57f801b160a2bec57b859f1466076404f86fb0d8623cc23c870d143e12841418639057224d40408903062637fc1f98d010335027e00d8af703ee35e44ad8c5a81032bec2cf8479060e0a9450f8283057225e4096406b803607dc57d8af70b3e28cc2b28d79115d014e00d81f715ee256c4ce8d7918b5006e582801b1602208c4a886f507ba3a3c57f82911a560b4457d8a3303b200846dc80431aee3b34029808500ee2b2c19585c90b9e00a42838a99122a243c37f831301ae3a944c5806b0f16078c2928cb71a7e) (ReplayFast.packedGroup 6 0x124c28a8007126a008c0018007003224d44bc8af716b221cc438895b160a10a405289f30426124c00d8003014a2c1457b8d050d961d1c6718c9511aa0bca00dc521054a000c0038011126a006c4bc8af716b221b43d1895b0c5a10a405289f304260bb457e81cb1b8e39140428141037a32ea011cafb156a05fc0e28904803725e400180a5000e24d44f98a4b19c60064214821315ee048457d8b5912b621b46e387a31c8a17f406d4007803627cc00c80068037000c1768afd003202942148af7012a210c525801b024e2824395871d1376270c179828f022d006e5828095031612d41ff401981422c12003c00300222c14052842900323304003800300222c1400c8cc106e201043f540079086261452587a5000d00660018af70c5a25e40208d448023009c580400d95ee00ac6bb8ca1001a34ac1ae89491b1a18b402986e310de2164007400d801a32dc58286751432076c476400f800602942148562801b00ac6bb8b0519422bdc3478295055e34ac696894915fe1d4c6c5828f0b6e1a9469f81e28007006c00686f5008635dc0088cb71db202cc0238b05001e39047668023173600fc494836d15fa3634769857300322d844a48bbf154201ac57f8db9004a08d42e386b90f82052c5fc83b1014e000c5828ecd0086003c720800d008e36e400d8011004624a457e8573003232dc6bb8d8d004a08d42e386b91db202cc7698b6112922efc55087c10dea052c5fc8b9b007e0db403583b1014e2bfc72a8501037e04bc0174003826e0514786804d000500965828aff00360044011892915fa074472a8313001a00fc0fc88df0822082200cc0190019008e0068019008e003c7208a3b0036003437a8ea5008635dc0088cb71db202cc3578b051d9a2d846cd880100462bec696849d0052009457f402995ee32842ca8065012a1a3c0a08bc910d61bfc550806b1a4a3a5c0c48f1f17f20ec40ce80a7026e3a3c3c682ef00710096007802315f6010c58280511a7e004465b8d2d1b3a35dc76c80b30d5e39045b08d9b1002003437a8ea5008e00842db835f0a762a840e78025160a003c1e58e67013d00967478071036d008e0218d77002232dc76c80b30d5e003c7208b611b36200469f800d0dea3a940238b05004a0ae43f28afd1b1a2bfc6dc81d11292356c170853b154234ac11a81cf1b3a008c1a98129016e07cc0494023801a1bd475280431aee004465b8ed901661abc0078e4116c2366c40080251b72356c29d80471542073c7668a3b0fca2bf46c68d3f03a20ae45828aff05c234ac6ce80230ae608d42e3814b17f20ec44a4875315ee3284032809507021a3c43586ff0126046c16d812b034d00960218d77002232dc76c80b30d5e003c7208b611b3620040238a3b0036003437a8ea512f22c1476680330a762a8401481cf1d1e141401286ff062603545fc83b1014e012402b801b002224a202bc00f006600a474783cb0086020c00686f51d4a35dc0088cb71db202cc3578e4116c2366c400853b008e2a840e78ecd1476009437f80d517f20ec42828b0515fa2bfc0e081c70145012657b81411b66024402d8d7107060e1461380e315fe04ac58680a9087a01fa012c01100360092019c753008635dc0088cb71db202cc5b08d9b1a7e006c5828d5b020a067c6db817f06fe24a41674029808635dc0088cb71db202cc357800f1c822d846cd88010036003437a80470a76051c03880258532017a00dc00d0dea010c6bb8011196e3b6405986af008e2c140078e410c7218b431a8aff1b722bdc0ec84c706a6177c0d08afb020a14ec00d85051d1e051c0128ecd001e39040238b0500222bfc31c862d15ee07642ef8043196e0684082801b0a0a015c5fc8501001a1bd46bb8ed901661abc6dc84c70a763a3c0a383b1026e0a4408780a70a0e184c57d83531caa33940c9402580e2017a00dc00d002225e457f81d9160a18b457b8291021e3b340078e41008e18e42ef8043196e06840828c6b0036015c5fc86f51aee3b6405986af1b72131c29d8e8f028e0ec405380d71576289c3098afb06a60094292813718a60daa012c00d002225e457f81d9160a18b457b8291021e3b340078e41008e18e42ef8043196e06840828c6b0036015c5fc86f51aee3b6405986af1b72131c29d8e8f028e0ec405380d71576289c3098d3f15f6328c57e811d0c0e211c71e8d471316012410b8079031a3c7a00dc00f1c82011c582801115fe18e43168af703b2177c0218cb7034204145508d771db202cc3578db9098e14ec148810f032234fc651800d0dea3a9476681ad03f601640f9861d080e3c3408e85951e3e1ae40ff400d960a010c5808505001a18e4316805d15fe2bdc0ee829101060f2c0fd80e509b20092006cb01003600cc04880830a0a2c1457f8291038202ac00682b90022181c61f86e3157208b43d48e3d0f85003657e81f3001a02dc034401b960a028403b8029133e2c0403d801b008635dc0088cb71db202cc357800f1c82328457b868f055e366c40080910b2a3a440238b051d9a2bfc6dc82e11cfa356c15c8ce3026636cc2bb40a190d60c4c6de4077960a00a41fd8f0d00f6010c2b98d77002232dc76c80b30d5e003c7208ca115ee1a3c1578d9b10023a440238ecd15f634ac3a9829507122efc29d8875018e149c0538bf900261ae449480a08053))) (q (q (ReplayFast.packedGroup 6 0x441978a551ab614ec7488bb715ca321c0a3887516020f2c0f68031052202c4766851705620af40118003176e2c041e58e4115fe020c7488015002e0b8c00c8003160a0c5c58082e3002a0f2c04183cf19821ce42498ae107720264588809b09090066786852700320ea41d08ea500da144c286899706f62fe40ba814311ae3ab43d08a3b1caa23fa011c9d70abd006e0018b0516020a44044401996022bf41de80928023000c5828d3f1795003e0018b0515fe003c69f8bca801f000c58080b105220084743800f00062c0417483cb01062c1414880211d0e140c1688d2b02fe00ec24e807501c23a0418b81bb0329003e16881071a5600ec0c2400d9652000a003c0030f15001610287ac80072bfc0018a130db2003a001c0290006009c1768afd003200440038f0d0036008c0028025039600345198af70b3e01044bc895b10ca020436182e5053600ac00c8011004e001c78682ed0036008c0018afd039600940208af7005228cc04086c310ca0a6c4bc80b708b100ae3078b1d008900a6001802705da006400880071e1a006c011802514662bdc0208613009a00a418387dd0e0a000c57b80190022009c0038f0d05da006c011800515fa00ac0e5800d0b3e28cc309895f12b60024138802500820bcc361804314662bdc2cf8a0d148609cc467886d10f221f4307825f0b2e01dc27585f280870b94022881f07c2010c4b2404d80062bdc00c8011004e001c78682ed0036008c0028afd039600342cf8a330c26257c4ad897904be371c2fe804c808b2bdc307825f0bb63172015c0250036000c5198af70b3e0bb400c8011004e001c786802315fa072c020802b0c26257c4bc800900521f7448c82b9056a240c659812d103e0c1c1f080430e0a25945218c7880570bb457e81cb003600640088027000e3c34011800315ee167c519847b08f21b2c3618b63004a02dc28b82b512f2219414d8459025900a657b895b001228cc2cf804115de2dd41d2874d00ca207a012c62d15ed00365198af70f4621b443c8077001a18bc314894d068d003657b87a310da21e403b859711a6234443e874b0d1228cc2cf8041016e23ac70985f3001a184c62982f31ce215a40218032801b0a9457b8a1f0191001600182ed00362bf40e58b0515ee38844c880050d122dd2002c00300322c1449a82ed0022009c0038f0d0036008c57b8a3315fa38840e582b311de00944c8802b000a26146f4400385da00640088027000e3c340118afd03962c1457b800d03160acc4c8804500062c141768afd03962bdc00689910566062c00c8011004e001c7868023014a10a425d80290056033c2d088430e561cc44ff402985da2bf40e5801b0032004401380071e1a008c00682b315ee2c1471088ef03161bcc0128991005200144c28de8808b26140278a4b00822c1457b80cf00521cac1038044809f013c49b823b0c1201fa027c0b71496013c421804115ee39144ff8735148d02de0018428803f000c00f8b06806f000c01b8b06816b000c0bd407d800601f458340ad800609d2045c003011502ae00181aa8153000c05f8b068013000c00440a7800605e2051c00315e502860018aa2813f000c3b2409580061c82049c00302e10246001816e811f000c0b6408d8006376458340878006059a042c00302c101fe001815c80f7000c0ad40798006055203bc003029d01c6001886280df000c4cc8b0680cf000c07d40658006049202fc0031c1e2c1a02ec0030b71016e00180f880b3000c05c405780061ff202ac00311d1014600180dc809b000c06d4049800602ea023c00301690116001845c8087000c0a940418006029201fc003011d00e600180868067000c3bc402f800601ba016c00300cd00ae0018b05003200444bc82ed15fa072c00d8027000e3c3401182b31c4223bc0c586f3004a0294214802b000610a42fe84a68057391412f863b02b210fc204817317c20fac016400580062bf405284291c8a0564220843f047605446bd8609160a12ec57b885904be0014022800f0e6a142a014caf71b661cbc067402580062bf405280cb01a206a4615873119c6056421f8242801b000c013802b1aee06d43fb82ed1da6003457e8573177e0e4c720853b1d22006400880071e1a008c650805510ea031c04a86ff1a7e009401483450f8a0e346958d8d15ee1a3c0108cb71cd21ae46dc83810552277c766808c805300a450986d9001d00a600c80111d4a0bb457e82b5004e001c7868023039600a41768afd15ee23242bb8249069603bc1eb402985da2bf40158573004e3a440038f0d1aee06d43fb8ed3001a2efc1c9853b003200440118ca100aa363426f8875000636e42e38ecd03710096001802b036a0bb4769800d15fa15cc5df8e410032004401380071e1a008c6bb8ca100aa2a846c684df0fee0e4c29d8e910b2a3c7c6dc85c71d9a0752011c00315fa00ac6bb81b50fee3b4c0068573177e0e4c6c680a5160a0a3c73e813d1c9225a40f18ce3084a23246b787df00063c7c7668e91004216540118d3f06fe00ac13b8db90185008e06384a917f23a944cb401b800600ac0da82ed1da6003457e8573177e36346bb8afb1c9234b435b8d6f160a0a3c0f18d3f19422bdc3478021196e39a456c80950dfe1fdc1c987df00323b340038f0d004e3a444b481191b720cc2003c011160a) (ReplayFast.packedGroup 5 0x3c347528d8d0ae600847668c21175a149c31c8ca30b7a34ac6e486b91a4a004c5fc817502360e2c6678665016e129a007c009001e18e4610400f8006001457f800b03960a441b0822d0f1602ac63d80950072012454380510b5e22a2006c0030106003400740098012219c01b4009801200140018aff05222c146814009800a000c58280091496217c02e8b010796010457f886910ce004405a8bd903960a4400b800500062c142da885f00ba2c041e58aff10d2219c00880b517b221ac15c82b7002a00140018a4b0f1616d45ec8d1f0936332c4fd813f0129005657d81ef00761ba470a809d1cce005200bc28506c2250c7338afb00f6021c03880a1042a1bec36f803f04cd0056002800300762bfc148800b03962c042ea801b0b7a06143168c90802302ac008400f800600140e582910016060438f4005800a2bf4055808f01cd001600180050a0e2c1457f80b105222bf40558017008200cc0ed891f0abe06c457d861300f90016582801500062c040028aff0522002c041806303b623b2002cb05000a003c57e84fb0145005657e80ab00aa076c001801715fa2bfc05882910362028c5258e530599001600a800f00062bfc00b800515f62bf405880ab0032076c02a401980062bfc14881b10032184c2af401995fa1bc4039401780062bfc058818b0576145a002caff15fa00140378056800b05fc002401595fa02ac253800315fe06440588afd0c0a003c148855f03b6098c57e80ab015900460288094801f000c0078aff1602020c58280b105222bf41e58011002a00ec194833b066e2bec00c801701be04245e5801b014e2b3c309801d03ae30443c6803d021612c41d7850d074100760018aff01620a4457e81b100f900660018aff01622c040418291020e037c00a803b15f6003c00bcafd115e021402c8d78802b000c57f829116020f2c04186e7001e2c1457e8015002e000418b8097115e2bec02c8d78802f000c0078b0516020f2c57f808305221b9c058801115fa275c2af8a19161a2bec1328059197e021412c401592b612ba008c00316020f2c57f8083160a02c41488d850ffe00c407080e90a2d003e0018aff001e2c041e58291010602c42eb801d16020ba457e80a7002e0bec0088d31142a005200bc00316020ba41e5808315fa02ac00883a10a0e019c04f8db11086023452580471426398a00ac0671b620232008cb0115fa02ac1db860a801f003c0018aff16020f2c0f6803b052202c40308afb15fa01640558011000235e465f80510fca014c045401195f62bf402c8b0515fe2c341328cbf04b20242007c0031c820db46dc8d8b15fe002c6bb800f1292)) (q (ReplayFast.packedGroup 4 0x24000893b000e16d44bf802d005e01e45258041016e210c665805b171a23f2001c003000a000457f8291022e007c525804100be02dc36f86fb0af22994508898a800300140018aff0522045c00385b512fe2c140e5800b001a2bec0078361057200040348265002203140578049107a1bbc0e98dc48023003457d800b00210006005800d15f60004008400f8006002c0068afb15fe2c1400780b50ba20004008c003000a2bfc4bf8291022e292c5cf807b00be019c3f58087041609f2007c00500062bfc1488117000e00340548afa801b00140018aff160a072c2ef8dbf000a000c0048aff03962c140bf811f0bbe02d42e883ef012d002e002800315fe0a440e586130abe26cc002800315fe0a4400481cb000e2c143098115021e157c2da89290e1602d42e88001129a2bec088820516790026582800300162c040048aff05222d94140882f12aa0034001800500122bfc0e589790271003600789790019003e57d817f0076012c01a80d90c723082006c003000a2bfc0e5829100162c040068361057200240d18d1f0e05002e00580091b79003600486391279002e004800b050221f43f5400b8dfe2bfc5828313001a000c0028e4106da36e40078aff001635dc3c58cb71db202cc7698d5b039600244bc813916c202f40358aa11a7e) (ReplayFast.packedGroup 0 0x221ac57f800512d2000c57d4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008848000040080008000000004000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008848000040080008000000004000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008848000040080008000000004000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 122, 159, 175, 186, 207, 210, 215, 219, 229, 231, 234] 0x4a008848000040080008000000004000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
