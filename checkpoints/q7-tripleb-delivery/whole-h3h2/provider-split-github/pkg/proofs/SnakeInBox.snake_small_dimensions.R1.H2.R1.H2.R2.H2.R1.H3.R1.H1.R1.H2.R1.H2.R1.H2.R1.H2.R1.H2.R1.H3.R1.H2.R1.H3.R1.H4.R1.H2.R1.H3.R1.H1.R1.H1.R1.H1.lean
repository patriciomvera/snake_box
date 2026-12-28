import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xbe15c29847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61742d84b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043e879) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431823) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce19c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x14624c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xd219431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b44682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x111197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xee1a433827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x20220438841) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x14227c4781f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43a85d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de39c718a7)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x10aa13) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11218f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x610a212422843084)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ea1e43a865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x202384688a1)) (.fork (leaf 0x1021fc3785f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1a626c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x10615d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e1a1) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xae14c23817) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1b61742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c861) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x14227c4b81f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842e821) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x107151) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10d18f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239452865)) (.fork (leaf 0x18628c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1b43584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10614b) (leaf 0x7506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0xca18c22825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3746d89b)) (.fork (leaf 0xea1cc32855) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431823) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2444688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b616c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5a034)) (.fork (leaf 0x17e2844f81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43683d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10613d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xda19422825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f859) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e478881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45683d)) (.fork (leaf 0x10915d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e434839) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3446688d)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c871) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10a17b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394628a5)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10314b) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f45682d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d877) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431843) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43685d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16228448889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c71867)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12222408809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f85d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x11318f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10e1ed)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10815d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ea2d452895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac5282d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x109151) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c638a7)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee19c31827) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a473869)) (.fork (leaf 0x11018f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61b43584b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10714b) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0xea1b434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10e195) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3345686d)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45689d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x17e2dc53897)) (.fork (leaf 0xee15c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x18622c41803) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f42e83d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c428831) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce38c63867)) (.fork (leaf 0x15626c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10d197) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e22c456831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x19226444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x108133) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619431843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeec1dc827486870e1c1c482788677400480842cf859e38ea19ac2cf1c710cc61678e36865f0b3c71a432d859e38ca148c2911a9d0cae1488d4c86530a446a5432785223522192c2911a8d0a6614c8d4086470a6469f4321853234f218dc2991a750c6614c8d38853b0a746914315853a3482189c29d1a3d0c4614e8d1c861f0a7468d430d8016344a184c2b719790c1e15b8cba86030adc65c42ff856e32da17bc29b19350aa61548c8a85e30aa464442ad855a31f215cc2ad18f50a5e63682b9052e317a177c2b918b50bb65a086d485cf2d1434942e596860c520c9cb3f0325026659f809885c727b460389f085c3283450f89f085bf2d4c58988cd14f50b6e4c48a1f13d50b66392885e85af0f0413a42d5916a2a3446f42d384fe1b1c4bf86ba85a339444678e52859f38bc0008e30858f34943cc8d26858b08145a541b396860a540d942c1829200bc0a742bf84fe25f44ca8b51057b024404542b19926325414fc6d116990a7668b82811a310a6669a8d37052b1e845a942939a4a2e7c69342919a860a146a2428f8e322d3a0a0cd031a02335c5cc8cd8826704cc676400b801633f467681ab00160acc15b8cfd028232b465e8ccf00160adc14d8cfd028233fc6728ce719ae33646658cbb057a32aa0d5ccc1172a330a0a0cced19462e1c652400b857e050415b8cbf056632c41588ca1055232440d5829105260a5414c828f0016403c8068c208017002c617428f851e30f214cc29d188d0a5614c8c5485270a546324291852231d20d5c29f1905050615b82b305360aa41568cd319aa33046618cbd195a32bc6518c9d191631f40a082970526317462f8c59189a06ac625414198da050463342bf856e0acc14d8ce919d6335c66c82bb199e32f465782bd9936324c5c08c948577336466b8cc11722330a15cc2b9189209f462542b98526313215bccb3050632d2159c29b0562327a14dc2b3056e0a6c14b829318de31c46348c5d18be316462681a718950ade1568c7e85670aa464642b185620ab414f8c8085630aa464742ad98ee000c63c42a9990a09fc643429f85220a6c6394291852a0a44631429585320a546294299853a0a64622429d853a0a7c806900b183d0a7e0058c2c853b0a3c61d429b85220a5c6304291852a0a44628429585320a54621429985320a6c805900918390a6e0058c2a85330a3c61c429785220a4c6274291852a0a446204295852a0a5c804900718350a5e0058c28852b0a3c61b4293852230fc1498295200a400c60b429580163092149c28f18650a461488293200e401460c42938016309a148cc35051f2d0c618400b967e308a004c00917ae002a146c00917aa002a145c00917a6002a144c00917a2002a143c009178e002a003c009175e002a002c00516e2001a142c00516de001a141c00516da001a001c00516d6001a000c00116d2000a140c00116ce000a13fc00116ca000a13ec00116c6000a13dcb4516822d7213ccb43167e2d6a13bcb41168a2d6213acb3f16862d5a139c00b16760022138cb35001509be598800a84db2c9c005426b964a002a134cb230015099e564800a84cb2b1400542619472002a12fca3500150976519800a849f2364003424d91ae001a122c8d3000d08ee4688006847322840014233913e000a118c89d000508be44c800a84531ed400342238f66001a101c7af000d07fe3d6800683ef1eac00341e98f4e001a0f3c7a5000d07963d1800683c31e1400141df8f02000a0eec77f0005076e3be800283b31c1400341d78e06001a0eac6ff000d074e37e800683a31be400341cf8dee001a0e6c6f5000d072e35b800283931ab400341c78d52001a0e2c6a5000d070e351800683831a8400341bf8d3e001a0dec69d000d06d63368002836319ac00141af8cd2000a0d6c667000506ae3328002834f198c00141a3800e198400241a1800e197c0024199800e196400241958006195400041838006194c000418180061944000417f8006193c000417d80061934000417b8006192c00041798012192400541758c0600220b8c601001105a62ff800882c716b400441618b5600220aac5a90011051e2538008828b1284004413f893a002209ec49b001104d6198800482630cbc002412b865a0012084c32b000903c6194800481db0c9c00240eb86460012074c3210009039e173800081c70b9400040df85c6000206ec2e10001036e16b800881af0b5400440d385a20022066c2cf001103160e780048187073400240c18396001205fc1c9000902f60e380048177071400240b98386001205bc1c1000902d60df8004816706f400240a18306000204fc1810001024e0bf8000811305f40004087818a0012042c0c30009020e0608004810302fc002407f817a001203ec0bb000901e605c800480ef02dc0024075816a0012039c0b3000901c6041800080df0204000406d80fe0002035c07d000101a603c800480cf01d4002406180e6001202ac071000900fe0378004806f01ac002402f80d20012016c067000900ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xdac26d827a8417082c5a5451595de2bac5b0430d95ea2be45a882fb09ed0c1e2b48bbd0ac10bde2ea84f68597166c2b642bb8cf6245215bc2cb16950ace25b857509ed0a7613e867085372d344028bf710010a665a68af30f221ff2149c0a101ce09d2148c79d104a206a0a9c97f12f609da099c14d170a054a096c423083e2d7a077c9ef181227aa005c2930a2a0a4414c82a91a660a7418382f700160a6c15982b71a26340468a8cc1057604b46618cc11a0634046498c9501de1cbc5a3412d993632bc0998cc11a0204b46514133997a32ac65d8cd119ca04cc67c42f785ee332c186814119c10c1e1868141060e339467d800b1a2914566a88d5a852735bc6b685151aba0a4c6af4515855234bc191832b062b35446ac42a9862a14541808cfb05520c1c67345159a220c0467a8ced1a1e340c5cd8d0086030aa46718ce105760ab614b8cc685530a5c17b8ccc852f0c0428a851705520ab428982968a2f0ac464c451589d232a2289cc6700ca31a2288ce21000e388a287ce5f000a3982286ce6d11de39ba285cf31092e3cba284cfa709563ea2283cff1051a3fca184cff900123fea183c2f719a20c2427482b319590bde183850705620bda283c4e919550ac66498b4d192a0ac41c88b4685a30b445a9450583ee09dc47589ea8a072d3457985018f2e1ff227acb4b042a13b602b837a89d3328c0588ca489cf340468187710ed609ea270ce9d1d623acc7518ea51d2e2f0c747404d968e1a1459f804c840f23a45038679122908165a58205016a081a26ec28304f10c2e185834505d1136e459891c89b3209c412836a89a7253c4a482450d1e09ea268c8031699133e54f8a84899b261436286ba877b029c13c42d7877a0b5a075c41301d61062265c73d168d01960328b4a899315dc25c84f6898f133c2668274898b26945a844c38baa12dc2e544b58eda1dbc5b044b3951e2a2c5448a8d04f61d9c3b48b6089633e1c5488f88895f177417e8a5709f112ae2bc8b5486970d2c2b344a996aa15a45df8562894f286c5128b60894b12f42b144a393261ca44f5449b8fd21fbc5b04397816a09e20fbc993072d00e65a787b910ad00d647382768067264447389ec804f009c01a8b4900662d1c5a7886f0935009e01c803f004e00940fb815089431c444c989ec88173f3c7e8840b15ee2d4224fcb4f1112216223cc86f10ad00e623c803900662d1c22583d4893b2e84104449b8e16222442c448f906a2d8223fcb53118610ac5498a9916c111e60138025007e00d40198b47170a2d2c23f8b4887730dac48b41cb9b16367a01cc027004a00fc0fb847902a200d402a80390066000c014827d16922d542478b47140e2d241dc83c303962d3a247cb47077211445a34489944e27da240cb530f3e11f2227ca07089d11fe0a982cb169e21bc228447988f22d3a23ecb53162a0db423dca7f18022a0a23ccb4b0066009c5a3802503ee00d45a4803f10de11e45a3848b07a911e60a982cb08a111de3c7878688eb2d542b08bcb0ac911b62b08b5488d72d4c589836d14fd119e7dd82891f790f5650383d4887b3bd42138ef6886b3e1c7c48a9f154209ea218c2c302a50f361e68b54885b3b1c76e44019e7a0a1c79f43c59fb610c20fbc035007e00cc0138025170a119c5a78889168e2d245a7870b10de21620e5cb4b087a0dec2c58599081a08345a9837d052a2d1c5038b4910de10d40e9874b0e8e0ecc46388c304f607dc5a38a07086a1d2c38587b904ee072c21641f7878a07da1eac8e307a90f165568ab5156e0f145a384350ec61d845a9842f0801119e5a58b49168e05341658b4f10de11465a7871710b1113e38b88e313dd10262048fe4886310247f14401880210c2214c42916a1111e5458a8916c110f64478b4e88732c345828b60886f2a045a94435968e21bc385873888672c543ce8a7a88632d4c5a3886f0e1610bc39c81d30ec21d8c13d8b6111862c1454c8a84885f2c344468b38880310bc5a98b6108022a6c541442f96a610ac53d8a9b161a2d820fbcb490fb207dc3eb442d91c627da111c223169110ae2158b52849f2d4c461824f085729f460a8a8083cf079c5a442238446080c3ea442987d22ed41f5440f84f60dac47088ab123110365a5859b06f5102e7e785dd1fa110267ef828b1fc1101e4738991115622a20f3c1e503ce1f52201c36d15bd10065828a6307922d8455687e515950f664c783d887df255c556891687870f0c5a343dd91c60e721ecc98d04ed08361068b4a87ab1c341e7ca2713dd0f3655b84b70ac50f2e0eb81ff04f50f264aa895716c10f1625e856287871cdc5f587348783233c5a943b990f22d321dbc4fb176a13f21d9c947180625121d2cb4710de0e4a16fcb5306da0b7a1d0c9930e221aea1cec989143e27d21cdcb1510310e5e4c88276872b0a2c3024393968e281c38b87368723025c3698b50867b0d0419e438d85021e343c3438b95ea2b821c4c18f06ff1094210827886fb2b041bdc20716950de65778ab516650dde0048abf161a2ce21bacaeb160a2b9a1b9c949180225321b8caf515f20f921b6ca47149209da1b5c95912a609ea1b4c68112b224621b3c73b168d0d961e483cb04e90d8639f8b46867b0cf413a435b82ae056413c4359878e0f1413a424d96a2269412689a886ab0edc1d9827486a7)) (q (ReplayFast.packedGroup 6 0xb365968aba83770b340dd43a789320e9a18ec4990639026e24c809a8337169c0cd43578b4e0d5a0dbc621036d013e30f804e852f0a5c31f42b9852e33c415c85091a110c6614b83190a0e33ca205c467081518ee233863a8c6f18dc31d46699f0a3e5a333cf851f2919967c18f948cc73d647b746619eb23db232fcf1b066919767798f088cb73bc478446599de63c1a32bcef11e0d19567638ede8ca73a7c75a46519d423ad2327cea11d6d19361948e8a859f37f4167464b9bfe0b3a324cdd31bcd191e6e88de68c8b374c6f446439b4e36f2005c00b1b3119060058d968c7f33c418c42978c7e0a5c664463f998a337a184cfe906110cae7f3830886473fa47f643159fce3fb20d5c1ab1b010bbe0d58d7e801706ac0058d8285530bbc6b341ab8c7e0c54195832303560aa4698463f85de35aa31ec2ef1ad10c267f5830888133f74204440b9f9a102a31dcfcb081515067e485408c733f1c2a044679f4a119a31bcfa308cd144e7d085128a173e7c28944e99f3613a219acf2d06690cc6795833088033ca4200850b1e6d10062008f448c6b3be4319cee30c633b3c317cebd0c5b3a9c293ce910a1f0b4473e43299c9a0ca2193ce4b064d0c8672383208a1b390c18d42d1865a14342878e4105a23952287c50f1cc514362868e70859f384416743119c1e0c4217fce0b05fd144670382f0865b18ac19685111c0a149c70b45118a223892315cdef0c533764313cdc30c4b36bc311cd9d0c3b362430dcd75064b0c3c6b043199a0e0ae2187c5090c360c9418c8d291a0a0c3a30dcd511aa514266778507998a336a158cc5905610cee62b82b086130cec18485071fed0c261848ffe86770cec28485071fe914261848ffc88cf119c7dc85091f5d119e2338fc28a27144c7db85091f59144e2338fc089d313a47da85091f5513a62338fbe866b0cd42858f3a866b10047a443318662142c79c433188023d1a197c32f0a163cd2197c4011e850ca6194832f05a23972197c50f1cd50ca62868e78864f0c9c19482d11cb50ca62878e68864f143473b432186420c9c1688e58864f143c73343218a1a39d218dc31b06420b4472b43218a1e399218dc50d1ce50b3e167831b0a4e387a18dc5111c590c4619a83110a4e3872188c5111c550bfe19882ff0a4e386a17fc5111c510bc619782f10a4e3862178c5111c4d0bbe1778329035634b419042ef9aa2355a15cc2b9064e0c6c1888d2a857335446aa42b185fe13a415882f105720bbc28943ed9f6214747d9423b948a1e442cb40e786d609ec48d823b1295038e0718b5101ba039c1f6838909ed061614081a90309133e5a988c3099d186600088eb118e22a230bc27f0d821aea309cb53101a202453d430b80020c2a045c27f019202a404545218a422d3a186caf30619133613f84cc88ef0a0423b44b584fe02b404544b395122a2c25a84b2885f09fc04883af0115101e0008406874309fc1d04009801210ba16ac00505a90c1e1838b548c1b1ca4169408580ea021420b4605883a2e1420b4603968e1ce45f183608c0327b45f989f48bff2d344028be51005031e14180c68bfb20045a645f98ffe2d322fbc805169917ce003889a87cb0f945a845f1800222a22f6c289159517ae53e8b528bcf2a145a945e394fe2d4a145c28b1655178653d8b528bb32a0c5a945bd851a18c2092c125168d16ce39b8b468b631ce45a345af90b22d3a2d6c857169d16ae4d38b5086ef28941bb42e980020ba22d4c0b1168a1bb22d1c9a916a11686140818487c70f8c5a843e787ce2d421f4c3e916a112b61f68b50850f0a1c25643eb87d62d422cfc27f0115047e08f8b46825304a45a3412182422d1a091c123168d049e0938b46806309f4018420984122d2a199c0050665167614485b083e707cc5a441ed83da2d2203dc00300f507be0f78b4883e307c45a445698ad22d522b1c56316a9159e2b38b548acb15945aa459785021e1a16ec00705b916563ea8b488b271f745a445918fae2d222c7c28d166516360048b388a7f216c5a743138ffa2d32180c27f0d750ab642a8b4e809b002431e4025804a00b4026404b80961a1c5a441ab862606ac6858d031a020c040d58d0b028234046818d0d0eca33b46788cdd055a33041478cc28603057c5a341ab8a7e0c0467681ab0b1e14fc2c682ad19be331417f84e905620bc415c851305de315c5bb8c588b1f14fc5a38cd919ba163415641ab99ae33740d582ac8b1b33040688cc28b132d3c43780388b0310641bf8423083e08841128b5e83d707ac5a4457f94061c5c1714345868a0d2413a40e181ca038413a457b968e21a436783668af327ac60289f08a3f2d542b485671782147a2b5cb4b034a08441064561858601740a44559897609d22a1cb550ad22f042b345138a2631aa180c30119e9102e2058fd48a83102c7e9453f860233da158c2b1192d13a62748ca68a7b2d3441388008a7737544158dd68a732d344128793100914de5a68825100a079440f4535969a2d8428a8829100114ce77a89c11ded14c615b84970eb6052a297ca07006627b447482768a5b0b0413c452b91de0d1c4f6452984f6001413c45279c2a0adc70945259bc637545d68dd68a473a8c4ad8ea48a431c9442a451f91de27aa28ecac116a5146e04482c48a33286c4f5451788be11cc0fb82e289b7) (q (ReplayFast.packedGroup 6 0xc9a326c7390c990bbe16382ee8fc70b1c154430f85620b1c18741ab858e06aa168c2b1058e1ce41684625858e0ac4312461d858e0ac430e432d85620b1c1964621858e0ac43104325858e0ac41924319858e0ac418c4141858e0ac40a0461b858e0ac430d8dca8c87002c321440b87da102a31dc3ed0c75144e1f685128a170fb428546638676198a330c33b0cc10cc633b8330866b19dc78e83348fc30cec7aa47df86763d5a387c70f0e2609da3eeca170b1d0bf645d82fd16a11c7e38f899313d51f6e0f5805503e11f665a882fb08b60ea41f247d7969a209c14d405f8926053c0a680ab00be09d239fcac108d904960938b73024916ae463873e8b4716ac5fe85a28fab260c4c282768fa72d441d4837f08511e26501878887230e445a647d196a2117c21447659a061d9468042b996a23b3421e82b88f9f1adc51e847a8f9b2d3c24f888917f621523dfc2b1058e35cc19247bd91da1ede50f89f68f6b23a43d9c9ff13d91ebe5aa857d0acd1eb61f68f810ef619a431d850b0c73102431c83c50f5d1d7647088e504ed19064338b4c80170b1c320875d1ae21cec3d6800a8ebb0bbc005473b8432357219dcb551e9612f47a642c79a4a349c19d82c716990cee0c88b4885630ac43ae8b470d0a0cea39cc7390e762d4233bcf211e3e19dc3d8ca19168d1ebe7f783088f5b0aa40d547ab95ba2b6c2f041cd969a209c29e81cd10391a9610886a4827b051409e84188f53282422f86008f4f1d5437582788f4b22ac45f85f08f47340c0af8d00848b09142ec410f88be115a082c10f020a0f923d0c05f0f3700ec018475f8f1a164214fc29f0d9e0faa380cb470ebe19fc380879597c216c23c5c7610ec62d82380c701168d1e2636784c48f0f0a7c367842880a7009c029803083ff0c4c0ff85fc848b09142f047858bbe17342e547838aee158a3c0c0c304f11cde1b587368e373b0c76d8eed0e351cd639a891c8eff15bc5af477d9f0219a431b877b9f263dc47bd42279b0a089c6c347799ae60c6a3b7c5db0b790ae676a8ee91dfd0a5e5a685f917ea17f20a0c29702820ae23b4c0950d2d1d7619d804b05611d666c287e71b0d02160928121010a00fc13c475596a2025421284288433361410c8d868e9b2d2413c8697008207ca3a5c0af02911d2618a832a8e8b36b46da4743919e107239fc8ad0be1028e05180c68e7b07a4114842a8e7738f417e8e3e8cef3c7c33b8f208e7338f445d8e3e8e371974336865f1e2e1984198871a8e5f208c397473784f6136c459873597ba246a376c8250dd9080e10184d08e5f20a45b0408d811a167a393cf031e2d1c8e0aa8b5e8e3719947ab86371ed21c667bf8f908c6f18dc28584090c720c541e2832a8e13209c13d4707922e2ff448c47058d8e0c020e4cb470cfe245c0e381c917c2132a381c6c306011c0633f875f09951bfe5aa857709510b2e2bb82ca8dfb2d1c5098683168e1b3c43c85b28df7166c23645dd960617745a841c78392071c2d841d58626075426846f986e62d4a121c24304920b1206cc0d501b209d237bc9fd1416111a37ac51d0b362512378c237046a19d2376c79d103d1ac62ea86b083e72d240f68b9d03e51bae5a882f9084212b2338c36b106219c2374c2ad17f616ba372c48b019e115a23dc47b16a51b8e3dd87b904ed1b7e33d829c8daf2d443638b010dad1b763928b4710d21d743648a0706cd1a4e070869288ef1ee423b46d796a222e433546d584f60dac461894e8da727ec502844685db2d4404b82ec8da328fc52082768d9b22bc2f841d996a21b342fe81d90b451b2e2ba85628d831b7c41386bd90422fe440e46ad947e1ab235dc5dd0baa2b9235cc05500ce049a2fdc5ef0bf62b7a10dc21b04420dfa35bca8d151e09ea04bc0970d6b0a7c5a346b3856e16ba24ecb4b093a0dea358c5dd15c11abe19f80d900791ab645886188ab312e42ac46ab962a2d4a354cb510d3e1a5c04a84288d4f00ec06c80308d4b063c0f846a3846e08d413a46a1910a21842d7469f842208541bf469d854e16ba34dc1a90b411a5e108821504f11a4e24584568d1717542e5468996920114343c21503dd00f601e80308cfb1c74180467788e628545a84675869a0d3c13a46739486291413b4671879220b41b5466f948623142f8466d9e063c1421e8ee91d963b52335cb5113fe13121bcc7d30f9614fa146ca05051a21ec1bc4129968e04a45bf81228c7f15d419c85668c6b3d847bb432f9ea23c9419746339df63c3a318ced11dd518be7688ee48c5b3aa475f42d185a23a4a315ce7f1d25144673f8e988a1b144428646299bb637c2313cddb1bed189630d8dc48c4736c46e245279b62372a192c3251b3d0c3e1878d7c8a1f358c6be432d861e35da18dcd631aed0bc617886351e210bc617886331df90bc617886311dcd0bc6178862f1da50bc6178862d1d810bc617885271d550bc6168850f1d290b4616882f106360cb472242d185a23a02178c62105e218ac70446218c3e18a46f9461f8c3a189c6ee461d8c3618946e3461b8c36188c6d9461b864a18746d043538002231c4a788f711510c96192861b1b190c9618783251af10af613f801306a60af2187c319061e3592240c18102fa12022d3c87b051a284455a8aff16651426561869a8a0f2c843784499965a1de2233cb2d0dad) (ReplayFast.packedGroup 6 0x13945a786e9056e2d2c2c5812d00ae0152272c18b1691061e1bf8b4b033e06242d04145919617c2066c28104ee239c5a5858b16a6231c1b688370b5619dc27f83e509ee04d40b88145011202fc5af8279044203320b1c58b0259035e148827a819b2d2c02b82b5041902165798ae880c32d3c433885080b30b6c50f88ed0a09015610d820c8087034c04b86150c0e183c2da85c10b7617142e180cd06fe159c4778b4f00aa0d7c1ae83e312fa27fc2bf804313d901562b381871692033442c837f11de0a045a7816310661cac394827710ba01543928717168e0dfc1ab87290e561cb42108ab3115e1d741e0885701ae0214093804b005a018448a883913fe167427283e280ab015417e87290e562d4c1b6861880ab2d3c396871709ee13fc044805500b1058e0c38b49019a0dfc2b388ef0502058c5a7886f10a208b20b1cb4702b2159c0c38b4902c6213c5a64163819a21641bf88ef05022d3c42e885113d6146c24b88630162168427e8295015e045c096816316a60e6c5a582b709d9218e431841290af28244fa89231239146e5a780890dd20adc42b80370a35218e1408b4f10ba21441fb88ef13d6218c02b8b4a90c72d3c29886e890bb219c5a6485986fe23bc5a782db07fe0fd4396872506ae0b040a88b791695010e3968357008520de521822a84132d2c1048b790415033606685a101762d2c1048b790415061e2b388ef169a061c5a78869106e21741bf4187830e05e44388b4700822d3c140808903de2d4c43a88330e561ca442c827706da0f4427b8af30f2e22bc3ae8ab310c62ba243acb4f10b61ba2438c18b0b41061e0c3837f019a1682431ca6314b12176228885b856e13d242cc72d06ae0492116c717140e27b2115c8e70d99010e5a3804308de049a0bcc22b045a04b208ac0890fb607c405a837e81a718545a786070c1e17042e285530aee2d2408a85a10846216c0bc88590dd21c5c3968725168e1ffc42e80bb01a60dfc01b813290bb082c15a8b4a90b715bc096485990ae086c5a54857856e082a42ac11704f1015602a802d0411214e5a782b70dd104565a68577169203341bf88430ade0452428cb4f03ee1eec2d6484f95e62d3c43382810b5a2d4c3dd8a3d0d5607dc5744843969e219c5a383a50e2e281c36185ad00661b8a420ca0913fe0f92259c27706da232c47385f081af1c5c39686b8819b067c5a54097819a15dc06685530c0e183c2da85c10b8a2d3c5a4864107ae025c2b780d716922d3c08a83a481af140c06b818906fd035e2d084f9026a035a1a8c58f0965055602b82c3058904560968177022e2d3c39687250229045e5a786e9056e2d2c11084ec822b04b408a80571695045609982b51695035e05c8278819b0f5c04b8b4f0b6a17042e2884f169e181c30785b50b82033430a8b4f05020f4c1eb80970c0e183c2da85c111de157406b836307ae04545a58225044204b208ac115012e2d3c3208503056602245a58057041104565a4818b03dd035e5a68117168e035c39681590246210c28184f709fe02240c5805900aa00b410440d78502025c08b8b4707ae21045a68b4f16920104343883d045608b409640cd819a19045a48b4d10d22d1c020883d045608b409640cd969e0f5c04b80cd031613dc28187db01ae011c08a839281af07bc10a8b4a819b2d3c1eb80971692140c27b818d01120c4c5698acf06a203340338357080d03361eb8b4906a2025c28184f7031a022427f8b4f02aa1cb4428809707ae2d2428184f7031a17dc04484ff0006035c066820890a31c5c09485f70006015401680cd0acd05565a5809707ae140c27b818d0bee022427f80031082055406682210259213e4278b490c82140c27b84ff03121ff21d2cb470d060e92427c1870b420dfc0cf8b4a830f061c1bf484b947a21265898ae88a6f019c01f81ee880f16bc15b820c86af1c5c0ac8b4686a3015c5a54147917a101a066c51d169a2d2c10682b7058614dc267870880b305c45a3815911de005c007812901ae03341558147055e058402c414791de005c00782ab16be0abc0a38058819b0334105405986ae01ec02c835081af058c06b812c90872d1c5a4804102520a840c581ef045a04b2091cb4710ce21b45a480410245210604b8b4f0c821ba428182b709ee146c044803704151a1e5a485af16960adc10a81ef0112082a08bcb4d169e1c5c5038869006612844f685ad04ee2b545a581ad0f760c4c1c98b490322045c343483f969206440f7483d90ce21b40f6483b88a20adc1bd4839826603340964837830e16840cf8b4a80eb053403a8148906b26641c883e890671cac0fb4831902e0b040758278905b148c7564821962a2b7a40bc157014a053a402c2fb06e1200e0f580bb03d920064718a0713dd1ffe0ad815d16bd1ff609a8278885f02b42174403962a100a239c45f08e6238c4fa47ef8f460c623f4c7210f761a4436f43e396a20f8c5e283e48fcf289c39289ea8fcb282424b843b13e91df606b80cd06f51d7633986cc8e37283c50b8b608cef0bf43ae85f087db0fb43be433b87da19dc19d8eb31d8a3ab438d42a9858e35cc5a58b491abe08641548d7b1b1d18de1f686368cbf19dc32f432f867619dc19744e987da13a2200c677080118f6163863c8a1b1ce428643218e720c8230fc2c70562187c6fb43278e72)))) (q (q (ReplayFast.packedGroup 6 0x165a33ec6d90d7e19f2356c97b0d59026615180988a1f18f4287489d95ea2b9244dcb1715c9226633f891a912f2d5419e88958aea158a449cf17066112fe3c88596891b12fc2608274851f123422b40d181a20a3c5a34891829e2de40a8465f8cbe1982447c0cb0f35221e3f08f130801220643785ac90f727fc295449b9b0a126c6c3485d9a060594680485b90ba0b8c4ff885a8e4f3bb4393833090f310d45a948759d462f0c75246338c660cba438c49300c6054242ec981075a2d4242dc3ad16a12166116803591d200d242bcb4f110621942d7485182be1dac5a345dd8bba2d32092c125168d21266e0853b1b92377a3f7cb4719b21fba421c2db17de0e723c4caf50f1101c6038827481470d6c05147b3930e262c13b46e793161b9c180477f8ae61dfa292cde50a4a37046e44799875a17bc2614743968e21e42e0472d92fa1eca2e0cb47140e1a0c2d8453792fa13ce50189ec89db154c1bd420186da21220c8c1910f322d220c6c0ab0b3d042606480cb04e9011e2a78b5304f22a7c02340d39e063e4478b8f7f0662025e3ef8f688087063402186150b6a17042dd85c50b8614dc42c80d3012e0a0442887430e5a09da069c8590a6e170c2dd85c10b6a1854021818d021217141008537031a042402186150b6a17042dd85c50b86210c5a6897d0bb2168406985a112fa2d445a78a09106a2d4c14a898915aa1ad43d58abf0da6218442d40d3850207dc5a9829503f22d24474898915b627bc24b8419083a233c07487ab0a3a034a100c85104022d3c42e8b4f0b5a215c3714201969215dc27e854f09da08045a6409789e6025c2ec485185022d3c4be8b5110c613b442e88508b1f21ac557858e90b7295418940d3852a02c405780d31032216c13c4843908621c45798b4c90e304545a9472d8af2125c1718a1f10721064151872c908714dc30a8add0af2301c29b861515ba27b44ff8b510b8617042da8043031a04242e28a4b10c6210a42cc5370b8616ec2e085b50c2a010c0c685c5132200cc4ff8b510bb20bf43438a4310c6210e42c84ec8a6f2d3c39482810e5609dc2e185bb0b6a010c29b88330d0e291c5a9418d808618542da85c10b7617142e1818c88ff2ec41f4418d90862d3c5a3871710e20a042d0829508fe1aac2d7887b16960adc151819f140e06344c4897d10a2181435a83e716921784074851d10e921ee5a78b470e2e0a042d68a07072606340d681f690ef166c31f487589ea09e223fc869169906365a7871705c5042630a847f10e2170c2e285c10b6a1854021847f031a21645a485770b422d245a5819f16a628f427e84f7021209e434b804103dd210e0c58b4d10862d22438cb4f168e1c5c56e822d180e15e2436c72b0e5209da431cb5105f2176242ccadd008618542da85bb0b862d345a788590eba218c151875d169e0a0439486c716a2145c1f4486386da2d4a42cc8590e520c042bc80b1092e1b9c20c48598eba0db45a94857969e1ca42bc885701620c04151883905c5215e24b8a1f0831213e0a48b8b029520e650489ff07d11d765a7872b03f1063656e8ad3169e0634395872906da2d4a0c6cb4f05c628244ff83e905462d340c5818d1692219c189474383162d340fc8b488e5b02c4180447f8b8616ec0218b4f050211fc419872b0e5209dc2da85370d0d1b5e58b8ae88d6b0f04302468791d617c446288c90c0914de39582810e5209dc38b8b4705fa22b42ec447f8a6e0a0430a847f03ee17042e286870d6a210c5a646b583162d22343c6870b420a54567847a8d0f2ba435545e388322edc20b45378a6e11fc14081f7022a2d4a2eccb51095a2dfc1f345378c2a11fc02185b50b76170c29b8af51699167617c82788a6f0a040fb8b510af2125c2ce8579092e239c0198a09095a0bf42f8853716a5167613b851707d20a8c18080b10dce106229bc8cb0e8513b65a4857703160edc2d080b904f201040f78697169511fe02182810c2a2d3c2da85c10b8a170c0bd84ed15aa2b3c23f84ed15ea2d3223fcb5111d214bc4f68b47141212b45a68af303f22d240c582f90aee16841db82950172176413c851d00821f6c23f86868a372d4417d851a88f32d3c371847889db010c2e085bb0b8a170c5a681f91692062c276451b96a211bc25641f982fe05ec0fc8b4e89db168414a84ed13122b6c5a985e3119e1812276cae90d55139650489ec819b02bc20c4043819a18540218b5112fa27fc1714097969e025c0c58b4d0d8e07e45a4447f90da2d321c8c8690d9e16ca151c3910d6908065a889ff169225f41408af50f6a09dc36b86c7098a15dc45d84f681af2d242be80d683f3219c37185ac830f2bd4574415582aa2d2a08acb1515d1035e02481ea81a7067c5a540cd80862d445a7872b0e522d4c1b68b4d12fa2bd458a8ae8812f06340c58b49169a219c030caf50625015602b8278808f000c13d40438c0e183c2da85c10b86025c0698043008e2d3c39582810e5220cc06640478086034c30a86070c1e17042e28187169a000c28e8281169e015414a8b4b0b1608040d486ab03f22d4c471812d000e011c42186e900c20a340bb888b0af2146423f85310162206c1488708808f238c5a581a916a6022414a8b4f00062d2408a853703de0a8c15080470b5e0e4c5a386c9045a113c2988add0162091406b40558b42) (q (ReplayFast.packedGroup 6 0x1582286c6210a191c6638c8636925f153c2a882788a673b5c7748533125e3bfa4e1c2a103d912fe3cf84be93830294448403d80ba032c01e471d8e3a09dc348829c933b17f42fc80a3133926f615a814c937308d434d430b861609d24dbc0af109d26d643689ec936718ac31649b1915a0512280cb4d160214020ecc1d904f526be1df84610dc926b63ff8132838b07141b342258cca025c11245138a2618e207fc1d704f503ee07f80fb03d526ae25389f6844b3dfc7b28f911ef6089431c49a996a61adc2f3847b11861e7413d4283850609ea4d3caf5169925ee4bd827a916f009c45b42d185a218b24d2ca97153a2d824cec19103e11c5638a86790b652666052869692c7252c5ef894e925f10f4765430b86b20c2a31acb531ee23dec31a45cd8b9a17445af48bb8bba2c0427b43ed92c60fb2452c963114a22ea158c8a5125e366c15847ad92c61eb219dc8a512c60cea3dfcd9b125e1efa31bc9630c6d18b6452862c8c3f24bc6cd861e8cab229432a442d914a10b2187c92f061d0b464978d9b05a118964978d9b0c4918764978d9b0c390cb6497832c8c4324bc6cd8620864b24bc6cd8324828324bc0a041cb9b36072a30dcd9b125e186a321cd9b0c85002e6cd800b1b4e36fa204c96308110f164b183c4932f229476149959b3636924c7cd9b1b4526364528ec4930b284c34285b292f7230c36a8bdf129525e63cf85e092ef28b44b8c691128918ee14d863a92df23342f348b780a200c2391c24d128d1c2641287088c7717f42ff85dd116d05a627d872309ee05a427d463992c618ec31c496d9bc236b4311496b875a22a24b4cd9b125e0cb40e5873b0649189e31382fe92cf2bcc570496595ca304c45444ef89220132275c4eb09de0f9244ec97d113921d643a8e8e92c72d4c7eb8b1f1fb125866e7852492bf2d344a9895906d61b244aec9470fe9254615b85ae843b086c10e812c8d6317542ee86b1182a2b923fac36717b60d82101c22904050f2e3fa857b0b6607141e5494786260f2c2fe469b83161a6a4a1cb550afa158a49ec16b029524de47588ed04ed0ace17d82b28c5318a4286493188362e2420e47ef831e07ba365cb55096e18543654319925e0c643f7492f99820344661492d93fe054c300491f88023a6a489c4670ddd1d9613a80ad08250c6618c81410eca33b2474c67911d2281c48d49118afa1592486c04b0092246a485c0b1074123f65a38159119d23ee1e0894a91f30bfc6ef8df491ef0344504844505c523c61d5827491bf030413c441588262f1420a48dd9eca15047bd8f8d09d11e263c48b508f3714f43cd48a7831613da040c3e5010212b217fc8a705fd0ac645382b08a1b229c2864311914e0c42325c8a70c950b3e45382ce85a3229c16843eb96a209e41bf82f507d5236e3868a0713ed2366151830091af2094413827a86070c0c17448d58832105c24b83c1129d234e05a80b303e10fb67b88b5305e23dfc1f686691eca18dc7ae84b11f211da625683e905ea1da22e9c5cf0ba621fa468c5d30b79233e5a3804102510ec61d8898116a11b5e4c486d684ab15dc2b3425184aa094416248cb8f3e2d4a03cc41d00f2104a464c3470b3611d2460c78d107d22fe1d483b105c50e2e4be838a90bf262456f47458e1621a442f47079bc6149429d87448d03018c09944db86d6136c3408706897b12f45aa47ed9b0a1fb46c345eb96a6178460885ea917b27fc47189f49177229c7b88b530a4e377c6fa82ff1d063a5c7568ec31daa3ba477f888705e23dfc33486230c521434315862d0c5e18cc7b38f7b1f26142c20584090e920f142a084e90c6b3e347c784b11eba18d2451cf871f122a8445148b789ee06460c88b4c80b305f40bd872b00b11ed639587b4916b0acc2ba88b3817e13fa458c0a3062522ae3cf85969153192456f476d8bba175457347678ece1db421a4829961620a440d48a79c06028c70041ab835635cc6bd48a59d763ae41d8898116a1228e7c380471f111c865a68af306251c465a68af50d9e0644434831285a71c4416944e588be139215ec10905791c7638e872104ed21fe10b821316bd21f65a68af5052d1f7e24582c089e7054c279458d963616323cdc1ff04f51d7e58a86ed0e12207a39cc0d103ee27aa299ceff1e0214cc770862e8c930ec44be8b50844b3e34289421d843a08941bf46458c9219146ea8dd71b9a2eb46e0466387620ea42bc466193fe25f44fb452d969a2bcc0ea41d38b62074c2d9433581a216b20b1c59902c50cc63cd8b4904fa00c413b804b0ebd0cbe16b848b01d614b2194c33506510c8619a866085ff0bfc19042ef85de364a0d5c1ab1b290ca63ef866285e31f7c7b542c786623bec78a42b1865e1ce415882c705e10c9e193873906523a323f0c3271d1110061938e86866310043f042a79e320cc2051c0a3169a21fc1538b4681472d2443e8b4c804300840514127968e056408481268f9f1f3c5a941d983b22d320c3c97d030d21de43b8b548a37177428d412390d2048a352c6a516911e8606587a08b5723842d546a18d422d3a337c98d0cdd18fe5788a3d15c10d0631f8b54807b0d0401e46cb96aa0cfc36542bd801a0af2447c05d111d20de4c88836808f154402348a189720eac179830a8b47168c5a8489f8d7e1b6c18046e98dd22d3a36cc78d0f72) (ReplayFast.packedGroup 6 0x15e401a87050ea21ba2556cb4d10ce26ca555c59b08e90a2e1458b6095532d1c36783a4954f12ac2b34aa58172030c1044aa3852a0b1254dc86716991de63bc8a998e761d924dbc063058626da143c15d050d2a461c288e312b6247215dcab3057525fe2f48b5e857730244bf8153006a0aea277c5e909dd2a1643385ac8ef3143c3bc898494e70db40a24a6b840a29aa505c9ff006a282a076c0e901da0e124dbc493136d298e77085330cda221c1538a6294d329a47c34a1390ce26ca4cecdab1b6a26745a645ab948e16aa4fecae5182a2b824e6c0cf058602bc2458830936716b45f8853e935f21a438b85ac934f377c188497b82820c64676860919b110de2f38bf9086d1c4e2008a728cf32d1c38986788d7b02c435e48bb9106207a458c8e31521209633f85b08e9b006c31dc019003a1d320b4c63b16aa25f40b4470f9d62195231dcb53162a22745a646258c5214ec5a645d1969a189429d86288a5307cc41f88b086773a3c6e08e7b067513ee25b86fe89af3a3c29189b287970cfc4d743c39b6a2122191c34d0972158a184cdc113990936191830882d32d3c5a48a8502d209345a584b70aee2d1c4fe856311de08b428e859b16a623bc5a38a13169212dc2bb8b4d0d9e21a431d8825104e13641e1834d091619d407080ab11221c5c1c9857b119219fc0b58165152614a2126c4b70aee2d345a386cf10d218ec5098281031613dc45d85d50ba2093418988ad0e1e0f2a1e1cb47078619fc4bd4169969e135c4fe8a8516962d242bb84b70ac627fc477844908a612240b444d793fe2d4c17187290e56269c0fdc36d022905a65a484630b32162c2bb84b702d222440558675031613dc27d84d703fa07ec0994a939692063c27d80c303dd225e11b8235112d18de1908ee90cca18da0ffc57d03fd189e29d862683ff01240ff49f1869a27c433a4a91944e22243608a8e89131c942444a8f86d61b54546c68f06e52a1653f8b5295070cfc4a1428f819e0a3a540c7e11d35022e11b808a91a30a94468458d9452163253fcaf1138d081e255857d040d03362f780cc94fb1c242ff499d8a4e293a064c0c9133925be384880686572d4c589896e862b0c541954a7b907e0c4a53cc2a1025129de42489c88cf32d1c5098679072129d60a0831a94e73a6c538ceb1131d288e44782748c6f18dc77f8a231f2127365a68dab0a762732520ce7b0a211b16362885893fb2d545a78615134e27fc5a981151492291c43682e2938f28f408a49b9943e22f24cec0ab02a126364ca89c68ed302bc44845118a22148c36d464b96a211bc3b442bd8026005415e43278c960c9a167c2cf064d1936325864c88130b3c326432388120c8a18ac409062919564c68654932b263476d498f931a3b62177c2ef132906ae0d58994862337ec18849859b22263a4afcb1f16a525764ae8b468fe3257c5a343cb8fe20f2a14bc297133923562f188d492a327f45a747158e2a2d1a464c985168d1c2e4648b548043007c01046778306065433b42ab81460aaa304c70b169d130626089b888c7182423144bf948212fa3fac7f5168d239606889508fd323943f44a6f94821e7c23b41938322064a299c533057101ae039806b013129b60208159042a015c03d49bd93fe1eda2a4c7ff137a2d7a0b4c15b02ba1ffc0b485cd0a92292a526c04908c229324d2c9a51f1129ae1ad814c90e7028c2d6486590e6219422349f393e63e1a534ca971f11187e6f589c885ff187c17f439187222d1a533c79f10351c66332871894cb072c2934a63812e3d947bf8f7b1f223e341e2c50b078923f647e837e94bf0a8415a82dc89af2d2426b84df14af07c45b981ee85530aa44c7470b8e1622244fe4a55856e14fa528c35b1121293e29d8dde83ff11841b741d9849a07fc0ec4a4d86860dba3a4c8871f223d942858f7b08163e3420487488a83340c0b58d00878b102c27484090a820c8c1e28308949713fc5ce84f88ba317742ea84c48b7b104c41883c1050a0dac4a544638b06174423182a50b7905a60ad815d02d20d6a0b7c159042a01ea0b6c16d02dd290e384880d1012091251dc6c10dda09ea19dc52306751376048818c886b3e1c7c484350aa2153c26e4a398ea2183246ec8dd078928de5a98a8d1186179a51ac2c3029128ce05782c3109d28be41e8312938b153c27f49c39efe1eb43348f651eba12c44e242138426270a516c2f11efd28ae15a807485cf01941734a239efe0a9c04b41c5838a16ca510c3c1082905a60c78168808f2a840234a0d969635cc10c861c932f357c5a48b4b1ae60864506482d905a265a50bce970db528566fc831093fb21a42d747659b1e263a16bc2d70ec90f1e1e389fc8db73ab44cb46178db6185a508c74d06b62702507c9ff10da0b8a506c31b0395282e24b844b13e92806025804912290cce1c3833293fb02ac20949f982ce052a4f9c92f1f1127c6070818c93d3072c6db49db81d6104c172c3c105c9276634b820c93a7072c31143bd86fe0ef23a4c74909d2273e2a083c4939b188c31449cb88722ba219dcee11b9a1c1c6fc8311080237246ef86511d3637d475882ff131a3a0c32a8e97067525b66db8dc1109237244b643bd883a106418283bc939337d417f49c79dda1974336865f1126199404b8f7f138b3e44285863882df05bc5af4621815e))) (q (ReplayFast.packedGroup 6 0x170c5538b4d04b6183c30385bb002a17645a88b4b060623945e78615169e16d42e18aa7169a096c30786070b7600542ec8b511696000418181791326109421186e304aa154c1a88041017a09e2472c5ad10ce095421184250c0e183c5e7855306a2010405e8278916b2a24545483183221e5c0f843f9907a0c4c281883e86a3154c1098162802b00540bc8ad505d22d3c5a88b470e2e26bc4348351169e2d1c38b88690b5e0adc5a583c107e20fdc211841f084e08741fc8b4716962d3c43489af00020a14170844f0392063c26443f986160dfa1a8c3e7095a0a8c50485b3035a07dc0ed831286172d2c1ea84f500ae27e40b141c9968e281c471871706a21b241b582d504f607245ff889885c30a145a78b470e2e264c56d8add0f5e22d428e858b0f5628dc2f38b5f052a077c0038407126e09dc4328065035a1bdc4a581d3038e09ea0bccb4f11ca0ba45a7830b095a0fdc1f882e106062d44471822d0fce05e400080d110da29245a588910e0a04144e0835a82f305e457989c682f32d3c2648a4b0aee02fc1bf817900820fe4418884f00ae2d2a472cb470e2e281c1714831907a23921fcc8fd10620adc34e430b85d20c0c0008a0911ee0b8c38b872510da2d1c5a585d907e20fdc548889115e612041ad855114950b864c483f90bb212b45a3871705c1005600b8011002a0c2a516c59b04a9212e579884a84c718cc4438a2d0789096e55382f316a10086010825b04c62d7a425c989109520ee5a7886910752a2e54588e315e62d3c4328a5f0da627bc2c784a694bf2d3c43088830b5d21964458376817b1a5c2b381110b16058c05e87ff14bd0d4650d8a2516a62b6c56e8b470e2e0d4428e85e10bce1e7c432871503ed0d465a98ad515b62b745a38209052a11ec432856706ce12ac1a84abb9696166c1c74ab78a3a1eba553c61512fa00045a78b4d15ea283c5a98a91949204521e2cf711ece3dec31a8f930789295e4718660949f0754101827a870b11c41c2417391c6136a08fcb47012a11a40b9811e88ff2d4423f83e68ef318f45a58d731af61de251ccdb51b9e1c1a51ac01f003202941bf8418843f087c5a540c7884a02940ab80c6938315dc352461b863218f46bd87651b6e186c5278b4c8427084c5a449b39f2218e62858638934b2d542bb8322851f117c14745a3854602442d1498196aa162c2b88564887f122c33a843f0156224244cc9591131189e30e862686232674188496f82ae2702417c9a51f0d02a60548a348223295c5a4410d821a04440f547ef80ba09d23e1c2f90d2d1ec667687a306591dbe41786708d9b39ec26b446588ca1ec219ac8c70d99089e6c28d871696089c19a46c581621d4c0a44601816602ec10445cd9626217a2c1c6490842176223bc37f0bb1101620c849712890e3e10a805b09390e1e5a4837f0d3e1fba1c2c5830edd0d661da88a8866315dc5aa428b8a2a0a2a16cc2e313ea04c6475886c81db03b419c8b4d068e23bc4ff897d13da219c4148131115a24ac39a422b95ea07ea0a9c7c50f862452098c4930e4a018c39480d10dc621b416c828101560d12076c0ed169a2d4c4be85a6825700d446d40ed8b3604c44b780ed130204ac0688a38825726cc0768b4d10ce25bc3008063096e166c553849305b211dc09b812b158104c65a3886f0e2e16b43dd87b908ea054c30a86c4825702c430689ff00c6166c42d8405070a0e1c54888ad10da0cc4140835881db2d34433896f01da03443ae8ab681db2d34433896f0c02018c11580ed0b36124c4d982d908ee04c40ad815d026e2aec5608305070a04ac1c7841d0bd21732098c063096e166c16c847702b6057409b820f06b629541828385025604c420e84ff0bbe17a43bf4ac180c6166c5354abb92e626e24d9c59b096e2a9c4ff896f0f761ee443b815314721ca44368035115a27d4495891c841f26cc27c80bb0166083a459c8b309ed2ade2d687b902a628e22f6ca970bd929564b989b89367030c05c820e91570db4455496f8c2a166c23a47938f2625ba300ca55169a219c3ae89b30f72054c3004a558c2a1c2a23bc06314aa0532115c59b08ee1eec3dc84750c2a054c51c872904561b445a94a3993fe0b8a300c9ff0e4a18043748579147200d2362cb470d8a0e92115c729045511de2cd8b4d10ce2adc031853f154618542d687290eba11dc3688b5288ef1ca423b8153045708ac4364ab78b3611d2115c9ff006a08ac49d89f495470adc5514ab5819600c2558ca3d16a52abe052814a94ff25f453f4aad885a195a026c2c900992aae0d282789523018c2498a9095531e8413a45018d8e140253ec72f103d24b6084814c905323bc4ff89f48ea31e4c53e47058f3e1b622d3caf513f903b6076897d16a627f457a8b4c866b087c13c42d994aa0522076c2fd01da23bc19c834713fe1cd416c87b90f76054c49589f485b303b45a68aa905b226dc1a3872511de1cb216ccb4d10ce03b419c8aa90b3623bc16c806305fa27fc39a85a70926219c29f82b71106222c42782c501620a545a9882907910b6644482d881db0bf42cd8aab0c2a2f3c07687bb0f72159c0a98877095627fc17189ff02a61ca401a891d125627d2076c59b0e0a018c24980ed169a124c03188670b3626bc29f8335168e0adc5354705955618545a68725155a1eec3dc8153125a) (q (ReplayFast.packedGroup 6 0x2334589820906f6127414a82b7103e11ac16f837710461fcc3fc82650a690a26300827884b72d1c108869706b602540924229943e26242bc41cb931212ca09bc137169504e631983c4826f08a409b81cb12fa04e45a841cb826e0a241148bcf145a1854414813916a1051634f864a8273124c12d4137979e185430786070b8a16d42e18015004a08a4144898903962d4c4c4859b05fa2d3c2bb813713121c9428f4137826e15dc2cd8281131215e41a5872b0e5229cc436413782120d2c4fa8a0913fe2d4417c813702720b5209bc10900c62c4c4c4859b026e0b8457480b1052e239c0a242e1821222440ae884b0aee2c4c09b835b030e063c5a884fd057a15142a582e08273024415e813902490b8602782748513287c14442d5868a2aa214bcb4f14d60adc1618819103a1e7c3f9886d0b5d04de03189890b362d3c5248a47145a21b443d852b068a2d44504808d01220af434b8125026e0dea144c49705122b745698229004a0bf45a7861504b62d4433586c716a61ed41b64289892e08a412d8b5112fa2bd408a8b5284b700542e185bb0b8a28d40198043068a037a0e4c211039108a601282fd169e005430a8bcf168e1c5c5a5811d039626245038a2d11de0d244f78497169e21a422882b71696166c2e185bb0c0e183c0318079107608142c041f58f2207da0e6c59b06721eba0e5cb4f0e2e281c171411d96a225f43c4411b823604740f641c9834a082a046c09d011905e62bb88a6820b2bcc3398ae880f30294055807881ff219c28140e38b8a00cc2128078809f2d1c065803b16be1ffc53c4025969e1854012897d15ea27fc171872b0e5207ec5a9403381560af2012cb4b0b8616d42dd8615179e2d4401285570aba00cc02780e30aba2d4400a85c30b6a17142ec869f084a20ec021802b04ea02441f281010319038e0718b4f10d21c5c2d782b711de210c5a58a0905c627bc56e8adb092e13d451a82790d2e18041058b5309ee0a5445a847a81c70f9404082a3169e21a438b85af056e2d2c34b820b052a13d413c8b530c02219458a885709ee2bcc51e87d704b607143e7404f8c2a16d42e18b4b004a23bc0198f990aba155c5a88b4f002a17146f586070c1e2d1c66c85d90d3e1094021804f01fe2b6c56a80e307ca0a8c048827504fa00a40fb883d11820c4a07fcb4b11de013c77085d916a2107c211869f043235cc18c863d1af61d947668f0b0fce1ec4084820903960a5407f8d73169608641778dbb1b6e373c292800b0c8a2854193869f087a024413a8345067a26740158e8f1cf6272424e852308023a0c184865309c2135c288842d131e14cc31786571dda221c3198f031ece224c19482f11f0219a41e240ff87ca063423984e50fca09d45128a1b00ba1cac394854906f6127414482b716a60db408a8b1515de29f2071cb4716a22dfc4c98b47169e0424104818d052a09d413e8029005607dc41e837b093a230415b85af103207341898725017b0bb448985a8809f2d2c2ec8b510d3e262450f82db07fe0fd43f3847301a222441f2810506b6040c30081f480672d44019800516a22d3c38b89af10d210842ec804e80672d1c21085d8804b2d445a785c30b6a1854012800500662d442e185b508421762019cb470e2e26bc4348421009d009630a80e3168e2d3c38b80250e2e2b6c50382e2804b009456e8a0705c500965e786150b6a02f40718b47004a2d3c43489af00662d4c5a5805d169e21a438b8211080e0a5405c847b14962a2454540338066147412a403384fa18542288b4f0e2e170c2da85bb11c6281c250822d006609dc56a81df03b60a5c23d82450006293a027c3e7095a0a8c50485b3038a0d9c17181ad15ba2b6c56a81f703be076c23d8807045203fa012cbcf0c2a183c30385bb0b6a170c00a8b4b017a038c5a38b4f10d2114415b89af0e2e2d440bc8991132611e42278497146a010c34b827501560f1c20c83c10846107c213830b16a609e414282550a3a154c2cd87ab05ca0b8414a83170392101c027802515250a5e5a8837f07ce1ad415186130bf9096e5a98a090dee0f9423d82a310120a5a0bcc61501c62d1c5a78717140e0b8a071cb51169600542e185b50b8a1764212804301bf042444784dd04e902f65a88b4b169e00542e185b50c2a2f3c4c48a1f16a6212c2bb84f7031602f450f844e817b2d1c23983e50122288a03cc04304e900565a98bcf0c2a183c30385bb0b6a170c5538b4d04b62d3c5a8801501be155c2ae8b4b017a125c50f80790826107405880af084208741048b15052a206415b84f504f218042648af3147a271c23d89dd116902f65a588ef16a200042278b470bb21084212821d017a2b7456a80e3169608742138421168e03444368209052a1b6408881910166165c1bf88fd06b62134001804109ea015c15082c300f604b43af895b02c2230c16a84fe81c727bc50483e50546038c1fc8b73008209e4418831310ce1a92071c4c901c606440208a2e817b113c5a385d916962d4410e8421094611cc2bc83e50e560344436820905460db414a86d902220644059859706fe23f41ad88470082015c150872100f604b40b08a4a802b2f3c30a8b4f0b6a170c5538b4d04b6183c30385bb16a200542ec842305d20fdc1f88b4b017a034439288910ffe15c42c58566817b2f3c30a8b4f0b6a) (ReplayFast.packedGroup 6 0x18403b801f00f201fc13c835b008604240c9819b055e181c0198b4b04ea017401381290efa0aaa03fc2f90842176203bc6150b6a170c00a8b49024e018405d8b4f169a219c0a1882b010e01dc041807f0bee0fa409e8b4714122d2c17180d11122125c2394143824e18540a18095018d050e5a38b4f0e2e281c171413d969e1c5c2c486c310b101e60308b4f00f21c5c09e818d169e01e438b8b4701a2154c2ae801f169a018409d85c30b6a16ec2e28bcf008602fc0a18279116e00cc13a418d968e025409385c30b6a11cc21283e882870be42ec813509fe212c5a940bf806602fa09ecb4f00f21c5c5a380d10aba17142dd85b50b8604ec030801f092e287c51a8033008602fe13a88b706fe09e40c685d880f3007c00a8b4900c204ec09385c30b6a16ec30a86070c1e1ba415b8b4b0b360b8c50480bf092e287c51a8043032606740cb831d036e276c057807903660174106821d0c0a1bac17240bf8c2a049c2bc40bb969e1c94374875b0af1007e5e780b3017e00545a48b4d169e2d2c5a9801f008602ec433875d0276049c2da81150e0a2bcc09e85530c0104f627f82fd0452009413f87ef080d018609d861502862d1c09e81cb00c22d3c093861511d6065400a8b491342268c16c839d0be2248c0148735007a2d2a103c2a300c301845a641cb969e00543208b488377049c475819504622314014414382862d3a09ec015169204f43748127169e18540dd85ad10ce2d320ddc84505c626844cf8312827b00545a48b4f0e5221b43718597169a219c0c388110a7d04ee00a8b49169e000409d86e90e521b8c29f8867169904ee30a8127027606ec5a78127027604f4000886d109a165c4088ae8837727fc171413d95ea2d3209dc2f30002049c00a8b490b8616d45a786150276000400a8b49169e1ca443686e30b2e232a09dc6e905c628241f282a30c8216b4371812f060104de5a9847b0bc209ac55e8b60825f0a8c40585f6824f2d3c00a8b491322264c3718ad515ba2d343ae886703ee14fc3c686d910121342071c97d16a20be42c140df821209d402e8132802b00545a640db8e2e281c171406980d20e5a052c8dd0499013e2a982088053170c2dd8b4f0052038c343886c802b185400a8b5112fa013c4ff82e2809f00545a88af512fa2d4c5a7872b0e5207ea012c72b0e5208a2010c88d06ed00565a581cb004a0bf45a780150b8616ec30a86070c1e04bc010827d0e5607e4476807900522d1c4348451040e029410e883b080e162c096844f0a62059c06d804e814b2d3c20c8497089d013e469837e805301e42e185b50b76171430a803301c609d420c8043092e02544f780ef14120fa2010c02505f617140e5813b168e00cc0978b4b16a604dc01282fd002a170c2da85bb0c2a181c3078bcf11c600841eb83d1084a108c20f821d01c6010c027803b024e15c42c5837f04120dec24e80b3052a02e415b8b1502220e6c27e881f06f20da40e887ce8043238c17e8b4f0c0a03a401089930e52128c171849710720a2420c40218aee2d1c5a58b53169e08a414080210212037c13a80a310ce00a4352826480432d4c1b685770c0a0b9418f81bb0d6a238c5a38b4b169e0a0408480df0aba008415b82c30b5e14fc39281df03b61ee458a839b030e178440f80b103a22af426c84190b52125c37786f306e60b34233850905da0b9c14c8313037a2bbc55c891880432d1c5a5837b040a0b1434b821704b606cc0528095027a0082144c0b111b109961ad812884530db413b81f70c3104ee0978b4b16a6072c01282fd169e170c2dd8615135e21a409d836d04520bec0124229889e238c24b822d146a07dc0ef81db04521a5c34f818c845318545a788e3045a2b6c23d8ad5140e226422882b716a60df41228a4e831b03a4302414392fa15fa09dc7171326281c171412f96962d3c30a805d025e05ec4c987290452281c171412f802a072c5a5805d00f2170c2dd85c5169e1854097872b11da04ec30a8137025e23b45a7872b002a072c5a5805d00f2015c032802505fa170c2dd8bcf135e21a40d6844f140e125c2098a35083203ac1e0827901c60a140e9836b11d2252c1ae8ab682772d1c01980e304ea106402184970276050c04a89ef14120492097c01503962d2c02e8079026e00945a785c30b76171430a8bcf04521c5c4d7812f0a3a09940fb828103be09d43d583c10d6a10541eb81430319099650382e2825f2d3c4d78717169601747478265132207dc23c828103be357c13a803319ae0c644cb812f089d099638b8a0705c504be6b98b4b04320bbc3f18d7b0eca36ec6db8dcf0a4a002c3228deb142a0c9c0198cd71f3225f47668b7900ae10f47b88ee11e16125c5138413146a10640758ced07821a5c13c83d70f56082c0e480b9031a249c6e0896d1f0e04bc75289c91a02194c3f085d1085a3a6c74286571d623a5c4c786db1dda0ae4336888711260bc41948f7f0cce0f14319862f0c5a18ac73d835d04a908a600a81cb00f2170c2dd85c5168e00cc071827508320a0402184970276050c0fb809508e604920e5c02505fa2d3c00a85c30b8a18544c48059169608a438b80d10e522d1c4dc83dd140a27ec5a88a090aee0be45a981cb04020db4140825b04ca0a042ae80de84cb0824132829500ba015c36c827502220234144426596a6))))) (q (q (q (ReplayFast.packedGroup 6 0x28d45a38a9b02120234061813305f20d6c05f855309fa02e41068087029902fe5a78a9b011a01da05dc275021201740a681030062155c2ae84f705f201da046c1dd169e0adc429853f13aa2784436823902a501fe0938b4f0c2a15e4395872900fe009c1b68b5280ff00545a48797169901e609380151692185424b8079117a2d4403f8615169e049c24b85790e521cac1b68b5280ff00a43c7802680f32d3c30a8127092e15e44368079148e2d4a03cc615169e049c24b85790e52282c5a88061805200545a480270f2e2d32013c029002a2d24013878d1699009e0938615169e238c1168b470b6a01842e185bb00a209d403f808d084a18545a785b50b86049c030805104ea2f3c0148191004e238c1168b4705b602ec4364027824e18545a788e3045a2d1c06581270c2a2d3c471822d168e00a40c885c30b6a16ec5e7801100f213dc27c80c30aa6009c5528a0f115a0dfc343408d82761a1a03fc27d169e16d403081270c2a238c1168b470b8621b4507807901810146471822d168e0004179886d141e014203cc61511c6018409385c30b6a16ec5a782fd00f20be417e805d0022049c30a8b4f11c608b45a380610052064400a8b490b6a181c3078bcf043a01fc17e861916a501fe43682e310a6031427684fc80f320e434389b480c300a40c88127002a2d242e185b50b762d3c30a8bcf05460e940488095169a03fc021878d0eba238c03f8061092e15e439c886d000202ec04680c280c32d2c5e785b50052064400a8b49169e185415183a501222d3407f875d0f1a025402181270b8616ec05f855d00c20a8c2a984f716a60bf41eb8025045201e420c40bf979e16d40148191002a2d245a7861505460e940488b4d01fe049c094878d012a010c2e185bb017e155c27b82fd05f20f5c179868700ee21b442940bf979e16d40148191002a2d245a7861505460e940488b4d01fe16ec2e181270f1a01fc094809500862dfc2e286070c1e01843758b4f022e03444368001017e2d4c5528025095e045208bc8530ace15bc03b82f309f2176455288550259030e02185c30b6a16ec2e28bcf09ee13e42ab8553154a02fa05dcb4b00c223142ab867709ed01fe1ed8a0f115a1a1a03cc0b1060101de084827500ba29aa030c8e305b62954068886d0002231413a867700a613dc27c85d90aa62a943fe404f926e1f9a014cb4b002a2d3c5a4802900c22d1c5a68083159e0a8c07f80950086024400f81270b8616d42dd8bcf009e2d3c3208b4d0eba034408480390dd2000413b812f11b1013e027851d0aba154c27b84fd07ae0bcc13a88b7125e0cac35a85e6809f01dc30a88e3179e16d400f8061168e00a40488b4f169a00545a482a301fe19042fb81270252020c04a80430b76181c307807f009e01e45a78029169a00545a482a311c619042fb84970186019403184d90175030e0938615092e15e44718bcf0b6a007c0308b4700522d3c5a6801516920a8c07f80830c82170c3078117040a21b415a80c3118e2d4a061c5f10cee04ec25784f7027e05c43bf4079954a13e427e84af07ae0bcc255856f06d20e5413a87ff00ba045c03c407f979e18542dd85b50b8600545a4812700c22d1c0148b4f0c822d34103807f003e024415180ff0bee04a404a804306b609e40018057022e01e424b857910da000413a8027011a13da05dc37316a5023617e83d70d0d01e60a6885310da051c3844029969a00a40c38b1516a500a630a88e30b6a00545a4801f00c22d1c03c80c30ade154c01480d1024e04a45a585c30c0e183c5e781750c2a16d42e180151692049c0618553169e01845a3807f11c612ac014872901a204a42e28a9b16960bcc04682fd169e00545a48b79022e00945a9408d832e015c02e80bb0dc621b42c982810b2e09d414a808d028608220cbc55301a216d45a581270b86181c3078a6b06f61f9410e83e882eb13e42ec83e502e211a43f2854900ae08741bf80b90411050e10f82788177049c05d8676822f2d3c3dc8597154614fa061c5b5169e007c03c8bcf09ee0bf401480c3169e00545a48b4d0e0a2d4a061c02516a5021e061835a80532d3430a801516922d3c3ae85b5003e01845a38a9b00f2049c2e18bcf007202dc0148615002a2d240938b4b016e16d400f8061168e01e42e186070c1e2f3c0278117024e18542bc8497002a2d2442981290b8616d417c82f306b6021c00c8057008624b208bc4f70aa601fc0a18117010d00a606082fd05f20bcc0ba82f305fa049c30a8b4b002a2d2442985c30b6a181c30785530ade0b8c41c8c0505b600a4096821d00ba056c3be82dc82eb13f417180c5824e18542bc8497002a2d2409485c30b6a20e4602801516922d2c42981270b8616ec2e286070c1e185416d8a35005200cc10e804300ba083406f80b906b5030628b83e4816f27fc171404f818a030405b804f09f9021e13c808710720b8a0a1c4f709f20f942b7817508d22d7a09dc2fd115a1762094cb4f0e4a15e43ad86e88177000402e81ba80f3049c5a68af3138e2d4a028c4e507c9009e01380510aae2ad203bc07700f1020e1518641062501e658a8b5280ef16d400f82b3024e02145a64061969e185438b8127140e0b8a00fc127169e185400f8b47140e1c5c171401f8c2a049c5a7801f0e2e281c171401f802a17142da85c30276) (q (ReplayFast.packedGroup 6 0x2d2c224844d16a627f44c481f712621a441e086f50a8503360578891019a25f42d38b52819b2d44066837f0bba0fa4256807d0b3903365a58b5106fe039c16180af029201944c489df083224c44af83c115ce1bd425e80cc81cf27f45a940cd8aee150a02ac347067e02845a6844908a623bc5a58b4904220a142bb818f138204440f780a3168e0b0c50387170d0a07242b585b103a6147403280e700aa1dc43b440a1803e2d34378834708821134477828d0eba219c0508a270e4a1a8433086e9007222340fb80eb09122d1c4fd80cd050a2d4c4fe8aeb0a2a0f2455e894f151e231c09b40a1803e2d34050867504fe1bc43ae8b53015a100a09bc67d04ed03365a887a70d622d4a056c99113ce1b8c09f40a1803e2d343ae86f1050207dc0508b5313fa1fec201872902760c02050c01f169a1d7414081f70de202842d38b528143007c5a6875d050207dc04980a108a611245a58867058602bc0a480650de20cfc1a38441089a23bc5a88137050a02b43588b52815b2d4c4fe8af3019a0a8c1f282fd04521afc05640cd8bee054c0aa82fd095e033427b415583ee08a401288d903a202b20a9c75d03ee0f9417e8229004a0c0440a86e88277205437440cd8aaa2a92056c36b0df202a64eb8734803f0d1c5a58441089a114c477801f050206a405484bb030a1a6c0c8818916920b0c05680eb028e04da056cb4b169a219c161828d168e02b40aa851d16a6051c0668003028e235c51381a303421b52066ca270e4a008426885f715d60a8c35c820d0d42033209bc7d3015a0a8c1d240eb944e1fa40a940cd80ca0f241b940ad8fa61e9c2ee8082815302bc1618b4d035206ec12c882b097606140c885ff10ce1a6c5a4401f869e0d341a38b4b08921104226845311de19d413f80ad0b3e0a8c09b889101520b0c03e8065019a10bc15f8b51169a2bd42d181bb003e1cac4f180eb04022d4a075c2d7065e10641e0828513a2072a00fcb4b058619844de801f065e03ac4e881a50b7a096428e813a819b02b42cf82a3026e2d1c5038717033a2d2c056859f05460e945a48b470e2e281c44880a9005e019403e82c304fe2d34434871507261a140ba8a1f144a277c0668187169215dc1c3801f0bf629245a9418784ee061c4a5851d03920cbc0cb85fa82eb2d1c3fa8775140e07145a489f7131215dc1c3841b07822d4c4a683b312a6255c55f8174833b2d444be819d1699072e1b5894c8377257c2f7889c836f17d42f2887e833b2d445a382a310d22bd40e281d8832f291c5a9413784fe289c392866116a210bc5a38b4d140e236c36e886913221fd438a827711122d3443487610ec6289c46d874503b6077c0f085f706262d4c566826d15de0ddc23d878b026e0f245308a9509a506361bf8930830f231c5a940cd968e25644ab895312aa02bc5a6817505461b24367836b16a20a141bf8419019a0fa44af85dd15c905d65a68b470fea25743b98514822f13f408b81f082e314544e541578792129c1b9415383ee236a0a6c9731379051e05787de82870714391413f969e219c2d6413d950a2d3a09dc20b006e237a09acb4f0dc62a12097c559059504a67b88f670c6a3dec7c98512824f2bcc57341178fb61e02062c0c5169903fe271818f09be176404087fc81df2d4422f809107c9032e5ed8918818b1b2429e405b893a082c02d8aaa806f082c01b82c481871c9451380ee818310941f440bf950a2d3a05dcb550aea12dc2b140b7969a1e5c433852c81170244045408d8546140a043c889157e163203fc43d1e0501e62808b4c80ef180c1b085b1054611941f24061892e122c4f74055968e281c38040518782233420b4043962a2b9a014c15d090a053a00ac0151695009e30d89c8802b049c5a78615002a2d4405b8b530e521cac0fd8af51699007e24b8a1f0831005609380151692185400f827f004e00a400f85c5006500a65a385890a5d009e00f85c5169e1c5c0198b46803f049c00a8b490b8616ec5a78615004e010c028815700aa1cac38b80d10e4a1ca400f8b4d169e1ca4395812716a60db40fd87fb0051007e5a6886700c2064400f8ad30625018602181270b8a2f3c0c285a116a60a54355836d03f600a40c387f7103602c44488497031901562bc8497143e28d2028cb4f168e0e9409e8b4c804f049c5a78615004e02dc395872900c20db45a94027824e00545a48b4f0c2a01fc30a860f0c0e16d42e18015024e009c0148ad3169e2d24041812911c601542c58b53148e2924028886d04ea042442984e500ba0fa421189ac80ab049c30a8b4f11c616d42e18015169201e4013802902522b4c041805500ee1394395872906da2d4a03bc3e50dd6037413a807704fa214c394836d16a5015630a88e3179e183c3038b4f0b6a170c00a8b49024e01e4013802902522b4c041808700aa1ee42b383e900a215bc20f842304ea042402e8548810f049c00a8b490b8616d45a7805507ca1bac1798077056e2a6c29f407f968e0e9409e8b4c80ab1394395872906da2d4a013c0151692009c3cb8b4c804f01fc0c88079024e00545a485c30b6a16ec5a78615179e009c15981dd0252021c0ee8191169e0a8c32083a5012a2d343ae808d01760004179886d04ee176427c84f711b204d42a980b1154a01544274087810e01445a7408784ea01744718a1f045a) (ReplayFast.packedGroup 6 0xe5651c8a1480ab2d540758bcf00a90e0e032838307650e3e513871e871b281c2504389892e289c427438588422d421b0c5a509dd01160228b48810b28f4042431b8c9e194443a8e9a85d70aa41b08997169a25ea11ccb5105d6008a0bac3190635044e089813281e3255c4aa8175091e19c200bc00f002e03c208dc5d916a22d24011869f023608e21bcc6091699008e011801d08ee2d42165c89912b219fc1654239969202041f28697023207b2078c2390c3d03a607480f1083908e6351823886ef1b0c1c94369942a37aa1b3c2371092187a1b0c99d139237aa1accb51025a17621aac141063233b43868cd88477007c372412f85020e3411d859704ea2d240c8812e85eb008c00e82f486a33b847668ed51dde01fc19082b9054e025c3338a628697050418c8ced07aa33621a4c8e3091105de096837f054205dc467433590da0b6a199cdcd1bc50cc67478523142d0cbe241841f12610cae32483ad12c909563f68254831b0ea40c6432594061b3c3a040eb96aa166c19c80ea86471a7c2f142f586fe0bd4199431f92be17bc573417d8d1e05f2022c045042a07b2181c8690605070e0e1894e863b019428e82c484e7281c1394143969a2d444be8af502850c5e5a48585062e2d2201bcb4b06fe00dc02b8599043a083218bc6a50d3e0dfc02281f28617291c463867686071b243fa43018a3a15a217fc05712790bde36185b280b7087402d42ed8baa0eb417642ef8aea166c2b642ed8bde172a06ac36d01a90ba647183ce83d322545aa4079969a219c03c41e583ca07a2172c2fd0322294c17b42e18baa24bc16e83b7031e09e216ec2f913890b665a882cd8baa1e9a060cb51012a0302165cbff122d07a60f484d0828b05140f642bf93222d3c05f870510d902fe4c88993169e1b8c05f42af96a2177417d83e2855717345a9429d9b562d34293829992f6265a14bc8ef067e1f9a149cf7f0cce26ca144cd73034a1de46dd89611b6e1f344cb428392fa18fa139c03513dd09b606780d113d509ae5a4890d123a12ac0f54265947a259a12dc6e1137e26ea085c10b02060f8a12cc8b111121bb212ac7590506089a126c43716a508e65a68dab078508c65a8845f0fa5087e255851d0ad102761d68ae0811f023c04e859e842f17742ea889a8417015c0994207869e223a0f8c58b0b322d7a0bec95906e505365a883ab05e604bc1c485d8825f0bcc26441218bba16d4573411796960b0c02e856a81ab2c4c56f404b80962d3a02cc43d1dfd012e09780d5040e262458988ed0e5605343de8a0916a21db402c83590dd62b7c0978a1f02fe05ec0be804b140e2d1c47688ff034e2d540f8837280971c7439588ed029a26243de8a07025e09f45898b4d15be082c5a38b5100b203543b683590096024424680951412085c25682f304ea04841988873031602fc08b4121969202fa025c72b0f7a281c5a380cf141223b40a6817f02f605f43e8821f168e012c0908872843f1c7410b41f18c2a0d1c0f84217842e0adc156421789160ffc427420b93122c4c51e8085169904be4c4872b11da233450f8b1302fe05ec37181b116962d245aa86f5025e12f425b8ade825f15dc28f40d591da1cac032820b169226243de8a07168e05345a88a0900b2287c13e829d11fe012c5aa8373068e2d2c10b80d508aa04ba10bcb4710e6048404885590291082e3dd86de840f262439587bd140e23b40a68a0900b22d2c4668a1f147a12f410387bb0dbe1cac0d880bf1699081e5a38b5116aa09f45a485770a3e073428e859b0dea16642c589770362033c10582170bb6081a10bcb5102b20d6c17c84ff09ee229c1aa80fe841704cc15b82ac840f175c3ff40f999b2040466b40f381e603e41f24201867a02ea0ffcb490dc616420f8c3b5051d050e5a88b470e2e280c43486cf028615ea004cabf001107865138a5683bf0cfc07541dd8d861fd2004ca310011032e065891c83b30f04466893083a3177c4bf41cd9692063c1088110839716bc5a582b700c60b120e4c68310de1d020d2c2ef1b0a06ac3f18d5f1aba2e946c341a192b60e8a02dc05b169506763138b4c832f0bfc0c3c3250c3506160be88aa804f0c94013408d8c8202320bac2730edd05562198b5282a70e3c5a54149945a2d520a3c1c9169504fe51f8334827709545aa413794262d3a091c9af169d03ae4888b5481cf11c446840cd867e07fa063c32316a902b65418b54813325d44d8408b8776022a036c06d01ea0262050c095018d019e152838480ab07345aa403f856e1b12017c9830b5500b61a487a08033007400c8226803f007c5aa402193261c0a00fcb4f003e09245a68b4b0882114c02a80a10e4a0084359812300ce00fc017883d0aaa1272010c347003e2d2c02a88ef08a602843928441169a00b45a587250d42289c5758aef019a00dc28e8b5300420f241b9896300ca1a44463820d00ce08540918b490b5e16b401c86e30e9e03ac0fb88d90d7100b637880370aaa2d4c4fe8993015a2d2410a820d005a20f424f40cd80360adc35986e9014621a431d8b4681430b0c0a34055803e2d343788b4b08921104226845311de02845a48055019a23bc2268441169a028402a8725144e19845a4857701ce17743d38609168d039e00f88ef0e4a289c33084410fa601bc33a8281069e0a4c5a8837f0de2))) (q (ReplayFast.packedGroup 6 0x64e30a83ca82572d3c14c824510ce059c66c812308a21c5c3dc81930ef2050467687530eb61c0c09541939bd635cc0d281931b760b3c50a8dab1471059e6f58d73034a0c643bc8193059e28540cd81670e4a0a2214cc29913ce02fc12242899ae606943bc81931bd60a2411e42999ae606941a587791b76064c6d58a39064e28546f541679ae62d2c67687a312d105466f58d73034a37040a8897b059e1de40b3426b81de09d2122cd73034a0aa40c98deb059e285414c819a847f122c519420f8c8a083a11eca15059d083e1ca82ce82cf059c50a41e3828218f20cdcdbb1b6e25820c2cdc10a760cca0c0c1810f721e340c24193801636ec32241679b763734383416199da1e8c18741519b82002c32386450a7636b46dc4139863e2ac2088c87f0221008e5aa8785004504c630e8624825f3a3c74b882c822f2d2c2a3854f0a9a2d7c164807513b1042e1d6836516a20a0420c410587922d8455e894e817b05e416a40998a3a0fe203fc27f06da233413b83d9013219dc077400d801a2d52026cb490316229c3e18110804b00945a8403b839a0d6a006c00d0e2e2d1a01bc3010bc100c628e855503e2179c27f8167125d00b614a8209005a0b2410e402d852a0e8c01b40258842218a011c1f10efe15a2008c73504d500365a580250022003c00687290e560db438b8725169a11345a883ad002a034402e804d096e0ec4016870510da20cc098803b0ae615bc18580230bb2108c20f80310aaa04bc06f820f06b500c602e8011001e0034018846d0216045c0f8403b96a20eb425b803b16a20c2c27b85d91166041201dc00f001a005418584f70046176445981930846107c0cd82bd047e08f4345402d8e561ca42268b51004a01341d884b700ba0044007800d0e4a0eb400a8b49007615dc0338213039a04e42268151004a01347ae8b49040e3c2c5a88ecd06aa1c5c66c87a30c7a1c9467687791abe1efc4ce8deb139239ec00a8dab035636e451c831108023a0c270898f005a148c7478e970db63b54777807f1126025c32186450c9a194c216843d0cb2197c25b857706021cac5a687290a761e7c7668a0d1f3218a47b882df09ae3dfc77083ff0c5e19a405e413990da20cc1858a4b080e0d5c10a80df00f60b240b08358825f0ad41648358822f0ad406f410583c623f205ec8870271013602e87290e560db43928b4d16a20eb458a80d11096041457980bd1066279418f80af0ac20b0c2188a6f097e1e44242849506ae2d2442384d1022e1364219837f11aa174c1be4025969a0134012804d0e4a1ca4395836d169a113458a80d10e0a21b4419810506da04542ee800104ea131c00a830b00b100965a48b4b098e2c542bb81cd004a1cac394844d16a20ec4263836d0e4a0eb400a8b1501a20a043cf812f04ea21342b180dd0472101c21b8301048a0c22012c86d0002009413a430980061d7a02ccb4b16a20eb401185d90846107c15e85cb0126027c27b84f90ae6016401b82bf856a0b243bf4059918e016215ec3f30bd20fec448815b06b61dfc4594059954a154428e824c809b1ca4395836d169a11345a88b15011602f402c82bf16961ca4395836d0e0a00d4436844d16a202ac15e85b90b8e024439283ad01a20c245a880ab057a16fc2dc8091075a00542b9856f118e17c417e83e307ce11a43f2842300990c26463867707ad01665a48577169611345a88ecd1b560d5438b8cd90f4618f43928ced0ef236d45a680ab057a0d9c0d58db914720da43f081511cf63a0c270898f1bd6022c6af87bf0612144476a8eef00fe190c322864d063610b421e86590b72171c6e080910a76034402c43d780460f8c45987e514a10136448815b0ffe07c4026439d9232245c17e8840817b1cac38b87290e4a2d34425810515e620cc3cf84bf0f22211c426872103aa02f440c4059969200545a880e711c60eb421e8ecd1f3212a42b48e8f09ae16642c5852300b20a9c19481cd02ee1f4441c8f0b073a3b844524151889a2d441d68015169600f45a6844f169600f42268b510e521cac1b6872508de0eb400a8b1501a21c1443688330002045408285dd0a36201437582b301220f5c25b857504ea22cc049840706b6172c02b83f307f60542227cb490afa01240738213089e02ac15e80910b8e16e423f8423083e07c4183444f8afa005458a84c7004a0cf42b140258e521cac1b682811066009408a810505fa17740bc444d8e522d34395822a8477117c11d4437815e0d6c2188057080d10ce5a8837f10c60d6a217c057086110660178276826321b400080af01a20b0c06f862100520d5c0ad848b092a04c44638419027e19dc5a884070bb222cc211877e883b0efc4e644198c42125c45e44178322044220aca0513dd104e39281e0880f2d441d6847687ff3b8415c43f98aee150a02ccecd16a218c402c43f78a463a3c73d84011d363ac432a8ee11d063a5c36d898c8387070c4a243f5968e1a0c0e943f191121b021eec0150f310f6e37d8b5487a302443e840f181e222ec1e443cf968e1b241d243c780c610321e1cb4f0e2e22021ddc5590dfd0e465a38717072108ae4be822a87170e2c60a889c876317742ea836d00850e8e552860109f10e6e3ca84ca83ff2d240bf817b156619ec0ff414f8916053a149c09705250e5e2bb84a4870b0ec44be83851261) (q (ReplayFast.packedGroup 6 0x3bb40698638811f3bb432c8f030cbe224c1494077897a0aaa037cdeb16962d2410c82a913d20a742004013895a17641f38b470546286443485b2801f004c00782ee80b300344fe4047969215dc0e6403790d20772018c8ef141211044f6402f96922d442bb81cd059900b60008b52800f122c5284001800e09bc027800704362d240168031169200bc5a885d5076a12dc0008991061605e41354031968e0de2016c4b70aee00541a78562800f03845a5804f043603144c8830b118e291c58a802f16a20ed425b80150002001c007834f00a6017439f85e70bc2055414a848b0d26043c22c845d005a175425b857714960b845158116805b2d241118b4e800f00545a580c5169e0034070804f0436264418588e1118e291c58a802f16a217541da84b702fe060c0778b47000e2d3c00680e1009e2644185802f16a217541da802d095615dc5a4868310de079c08a845f07ca0a8c01880e1005e013c4c8830b16a217541da845f07ca0a8c5a48683148e23843d2873302e2245c4ac879a8063281c3a0402d802a2d2c0628b4f009e086c4c8830b118e291c58a802f16a2175425b84f709fe0c0401b85e70216011c2a68547002a2d3c006802f16a217541da84b7148e122c01680590126062c2e58b490bd210441fe8683112212b403b845d02d900b6245854d162a00bc5a888e1148e231c000817f032a09d403f80ab011e224403783e507ce116422e8425006200b2023c0151696086c25b80c501c200bc5a88001169e175452388c7162a0c042f3810b1ae6238402789910f4a0c2c27f80cb09ce0ed45a6853b008e016413540479eba2d4421e8ee11d9a148c7478ced03c60ccc6bd83f30696191473d8015096e03942ea84f7169a06143268653085a195c6e08dab1b6a37244d3891f14e23bb4781832109fe2a5c54e82dd169e00341da8197114e09d4047806f07ca122c00683b50b7e024c51a8b4d087e011c3b582ce832f335c7b88e7b1692357434182550a1a065c7cc80771d0a1b3428885330c5e0a9c16380971eca3dfc3bd8f7b0cd2142c2058315139e13a47c68767140e0a344d54007940e1cfc2f381550916115c43281fb13ee116422e8a1b04462d242bb8a4b0ada153454b8b4d03e2001c28a4223968e003443783cd022903be00080c5009e086c4c8830b005e2d442ea83b501de09d45a885d5096e291c00a8058822b1a0c4708a070229079e0bf81830446079c23e411587ea0ee2047c48b04ea27c4055808f05462244023876b0fe9042e4348b4c81cb122c17686210d450386365804e81971e745508a86818b013c365821b005e2d442ea8183009e2d3c07280cf168e05fc08588e1162a003400080e1096e291c4638b4d10d203145a78b47169a21a4027821b005e2d442ea88e1001a12dc52388c7022a05e404c82fd0616055456a87f10b5a1f2c065411593222d1c3418b4f169a21a40178b510baa00340278a47118e19dc03b8171022903165a48179031615dc04c82fd06160edc56a85af10ae0314445824d02aa133c54b8a9d04f61c6c44c417191c2231c52385f10cee1a0c5a78b4d10d2086c0178b510baa003425b801515de2bac2d785ad10ae222c1e48171120e1c6c12f8abd03221f04172425f8d06241c38d87310b2a14e42fb87eb03ae103a0b8c8e1148e0fbc48b8171043e097c1a942e58bda13e215fca070335093604c824c84df2d3c00687cc8437231c41b404f969e086c5a5800d030606542f7817f03ee23ac4f58497009e0054000802f10b2216c5a88b47098628cc02e86a2843705fc0ca81f7162a086c0428b4c843712dc0bf8183032a08a417e81f7169e07ec00682e3133617745048b51075a12b41f182a304de23ac28c8865162a2d2c52388c7002a23d45a6821b0a3a2af418085150e5e15cc441802d103d086e25b841f0846177458a82fd049a17844a5829500ca0b942b982bf005a07c410d820c85cb2d342ee82fd09fe0b9454b85150e5e21842fb43af88de0aba05ac3af11e102ce05a80b303dd10e65aa8567179e159221bca3d16a510ce457866e86cf29c41b3843190ea3a5a20cc81d1546206a159c1910f2e1754159420b82b2082a0a4c4bd02910c4618889851ae605d2200cb4d0a7623e21fdcb490b0a14a202dc05b16950fe644383d887e71d9439d814087b30bc44e143d7890e0074182818c80b71094210805a8797145421c8ae6878f2d441d487a687772bc44be811487470e8c5a7417b82f624dc4b843a38dc60f0a1cec1a707390aee45c82ba8737287c4c589ea872b1a0c5038916870b125c245857887072d3c392849e86fb2d441d487d30dd601f413c4141828226146b98a74841f190c107423d86660d2c322818504790d461a88b5082ef05dc5a343679d66263a1b2ceb313290d66758899486371f8418d43578fc23a721aac401063506960d28dba8017069400541ab835636e21a5c1ab1b750cce0d5800a863f1efc31143198f7e36da188c3190a1d0c3e18c863c82830504287428995660a22177c3bb16a9080619c82ee833b08045aa4187830e06720b3c167169d0c261fc8b5486070f1c5a542f593120e1216fc4fb16a908ee1d4823a859f0c0c5a342af95ea0aba164cafd0b1d077e0ef8b54857b14741c142b587362d1a14cc30505e904fe470813e85131e5c35b88b9160229620cdc8e30f6d) (ReplayFast.packedGroup 6 0x238c005405383ee271a005c88900a601940058b4916a6026a07bc28d0d06281c38b89fd15d603161f789aa813721a415b87170d06281c030807503f202fc20140539112014a044c0bb06be039203ecaf3017e271a029cb550e2e014c5a8800b16920adc43480650baa022430386150c1e07e45038683045a27bc07b807d10d21a0c07b8a0716a217545aa83ad0e2e0adc032857501ca11fc040835f0846286c04d83cf0b8210e4173822f0b161a540b684990eed01f603e873505fa08cc1f1847901020dda044c06500162d2438b8a0700c221a434182b700ea2d5438b8869007202fc1d188590e1600b203ac6c31216213c2d9405394061b3c0058b490e2e014c3a381c880a71c5c0058b49056e019437e868300a604cc06787170112048c3dc84f28017238c00580c500ea2d52062c38b16a502e65aa84b70f0501d638b800b14060224030806500ea185425b85770ac62d4c229803f05a608aa03ac075001502260d8812280eb1c5c29b405394061c5c43480c50721002e5a8800b0e2e281c45f400b96a2002c044845f1432111421d805310d21c5c04d806511122d4c15b80750e9604cc01f8697000a2c5414880b904f5022647180888173214416740898016286438b838d045a27bc49c893f01720222080c1b5126a0b8c49980c79326022205cc1b1024502265a98b1503ee0db44bc405380a62d52040c1010225014e00582b700ca08341bd82950a3a014c2218717100224e4471838d0111014e0058b51017221a438b8a1908be026c22284410876019415b8b5306f614741068295072e02042bb8441072e111422f843b00ca0adc20688e306f61474106829514321c5c434856b021606a438b80e1088a110421d8b53078207640c683d300a6031c13a82d7048e12d2085c42b0bc209a4138874b110a1d1c3ab88db12c616c456683c912061f72040cb151486020205cc065056e1c5c400893911c60dec28e820d052a0e3404440b38f960e5204dc1bf104902265a98b150bc20db40d88122810300fc40d407d924224a44f74073896e225c3cc406b91260fe201bc33d1285002e05c81a7006e002c2ee8b5313fa07dc52480428017281c38b886900e6002c3758696801721a438b8081140e01cc01b80b90d0639ec0de8685034e01945aa82b716a62c5403d8d7300160aa40d286450432357c4448ced14ea27a44b0864d06f614741068b51087a3b3438b840d0b32162c747852301c2194c7708aad1dc2357c4448ced14ea14ec7b88b531f8a2d4421e8ecd043221a47ae85770dd607cc059827900d636ac2a08cd714ca061c4d38e8315020d9c74b8eed0db63c0c1ff8321054e025c7bf866900fa1b244518f911f3218e203ecb5300da202c52183a106d901ee51e812680d72d4408c806b085100de38b8869006e08440a5403796a2175401b8b5480db20fc2fb406b84260a94096403780ca0adc47188690e2e281c039820d01721a0c3428b510aee1bac0f980b303de09e4044888900c201ec08d81b30372026c01b83e9023201b403582c080f702e43418685107e2d4c03e851d037a069c4348a7b09a21b0c1b68a42806f0adc032820d0172020434186850aee07bc04480b3036606e41d381bd034e0b9c34c850700fa162c206829516a21c5c434841f034201ec0b7816b059e1fd401b87f9159e042c2d4881a823709241ee407396a2109403983e880fb21a438b82b700ca0dec102814a80e70a8c15b8065018201cc03e87f50e8e046a0a5cb510d3e085450382b700ca10a43c385d505b21bac3fa86970e8e0594039811b8296238c03041159012045208bcb5105f61754256408196a2020434f80b9034e21a417d8429095a2d4c083812281032d545a980b9034e2d4417d808105461b0c1d883e28103048c05c87c90d0a15f44348b51107e03bc15b8065041a02cc17d837b0a3a2d4c0de81a70e2e29ec2ee86eb0102046c13c8a0711e61fd43a3806105fe242c1b68a42822b045c5a940b996a221a407b80b90d3e10a205cc15f00ca0adc091837b041a0a5428e8b53036221a407b81150172055436187f906da010a0aac8e3140e2d4438b88690e82075c0b8891b05fa093c1b8815482e30dac492873c820f0a8c2ee86b1020e0c4a0afc86901ee0454157812303622d4c4fe899306da010a08ac0b916a204542ea886901ee281c1f282fd11c6136448d4155837e251a08bc80d0e12230c2f5411590d203dc072410b8e2e038205ccb5510d203dc5a880b90d3e10a205cc869017203dc09182b700ca08341bd82950a3a15dc5a981b116a221a408582fd07c60dc4358810709a1042e4718b53140e06c438b8869122a246c3e589251252042c21589f70d921b0c1b5836d04062b342f0410783b607da07bca070e2e0adc03282a307261d0407b81070e8e04ca085c5f7082e0e4a05ccb5500ca21a415b812303622d4c05c810b16a209940fb81db01dd042e03282b7024606c45a980b910d20a6c15180e481732d4438b8869017212f425b80ef03b607dc41040b98afa2d4443480ef0f8e02e2072cb5105f617541f240b996a221a417d80ef01ca064421284210d3e1a241db827901720832077c5f709a20a8c40240e590d2004c14f85dd0bf9007636588e313d5006e00e801b06b6033c21740e193120afa069ca3d0775032e4be8ae8818b057c19240938cca)))) (q (q (ReplayFast.packedGroup 6 0xd1c385814908860484089419d96922d5400a82de833328744fd89ee82ef3b8433681771dd905fe770865b0cae3bb421e8ecb02a905de1ac843106c905866768dc11dc2224c1ec8097110e3dfc15c8669148218e42e881611f21023e18d8067085a023a0b5ca5f094d05862a089f2828b3b8476a866d0c6d04fe433819903461d42033ce8f1502019a053c0a7084a178a098c0950eaa0ebc04e405180a21012003c0cf000d044652082b8813b192404e40f58d3a0adc10540f3873221fa06cc3d704f1030e09886cc81430cdc5a883a908c22d242c28755039a0bec526408d96a22d24024814480f72d2435481f280f30f8c07980f503e5019e2918a7080832d445a389a500ce036413a817707a100ce0198b5300732c5403d403396aa12dc019803901421a3c3488bdf008100de01b8b54808301e45a88b55168e023411b8b550aee05fc180872501062d5411b817f017223bc03c8b470e4a15dc5a885d516a617245798009147a0e3c35082e90af2141450486d315b6038c017879108f628dc3548041107a05aa046cb4901861bc422f83b50ac6023427540c38e4a020e05f857880f32d4c03c8b49046e2d5405c817f11de030a03ccb0110ce1e5c03c81d5010502de54c8310814300e434781ae80732d1c05b89b7016e2d1c03280a116a62d243cb886716aa08fc519849711c607fc02784a3001a00e413b40a1806602dc5a38b55033a04445a9813f119a287c5a888e305860194124824104962c7412181a7041a213c2f5859903861e7c3ce886d0daa0eb40508485032a1a5c2e9827d04721a8a088ce8f006633b466c8b47061e05841f9834b016e36ac51c8369046e08d40888e7b123e148c0ce8ecd14e22d446f5820f06aa1c3c47182190f463e640328ee1047e28cc21e86571dda3c2c24b8f0311260ca45a98f710962199400689eb1ae602fc6af82eb02623a0c09786cd057218bc131419d968e02dc032823f1466125c4be88bc82232d5401e81b2816f044416f80b682232d4c5a488670f2e07fc537816481cb03940ce40b782221e5c43380b703fe2d4c537816482e329bc0b240b782222d1c0198b55016e064c1df81bd16a502de088803302e206fc019811116aa15f405b41bf96a62d441d681bd94de238c559879710ce2bcc2dc808d09a2059426c839c82e3238c4ff88b916a629bc0b88735057624a445e40b796a629bc2e38437016e2c540b283010d1a26a20d9c4c7006d05c65aa8b530d5a29bc2be879710ce01e42ff82770dc61a3425b8301022a14fa088c11110962d4a0b3c171007e0a42088ce8f19da33645a3830f02c20fcc1a5818506d20bac54083330c8a0c9c18d8b490432357c29d8dc10f463e645aa8ee10a461c3c08881931cf63a0c74b86db06ca3bb432e866d02ce29fc5a9416796a23b3415c843d054e0ca46d58deb063e18a4366862f058e0bc45a984b10cce3dc47bf83c51ae60ac2088ce8f006633b466c8b47061e05841f9834b030a0da41758a8106661914193831b0a461c3c7708b490432357c29d8dc10f463e64785811114fe2d4a088cb511d9a10f453886571dda3c0c449832916a612c47b88665022239ec7418e970db60ae444382f11efe0f146b9863302ce1b34317411196a20eb45aa8b49009215f4088821316a22d542e385b90ac60c1c1ae81630bb106c650282c882cf36ac28641118b0e039a080c9e91ae60cb2019c03316a9020e368828880fb13c4088403396a629fc01983dd16a1014e24e8251064500ce01980830a3a014c34681c1037e076c5a98af3001a271c43280c703ee24e424086d30201014e5a980530106166c2918e8f0a7637040198f0b1d9a2d445a984b11ee233641878b47043206c4770843d035e01f467681611abe3e643d18765063235cc6f581670696258453b8a150ba20c6c5408e85085a29c409786571dda0ffc33682a7110e0ca417886651efe075c1e240539692219c3cb8a6f03fe014a0d8c0330379020e5a981b1096e020a0d8cb4910ce1e5c53781ff00a501f65a9800d00f906be5798b53138e1a441f881f70d6e1202041c5770ad1014e579805280672d4c0f280830b32162c5a38b5108be0ed40328033036206bc34880cf0dca156c2aa82ad01ce0adc4d685df0b9e172a019c065168e06cc5a8845f076a2d4c3728033069a09d4579828100a507965a488670f2e29bc0ff8af300a5020e5a381e516922d441da84b70f2e2d4422f854315e6020c27541e5896e0c220cac7b30329077612982570589076e4308883104617ca0dec8e3086606f4522833483af18cc3178dab05a10726394839a837b2bcc36b41b993d235cc19641b5868e0a3a0d9c34f0d4d06a60cc81a30f25069e032851d058906960fb89ec8343238c39641978e2e002c43485ae832b227c13b418d85fa004a0c3cad50459060e532840082ff130433a80b882e32c74376416f8a3a166c4a7413f930e04fa0b6c3190e7627a204dc09b0c5105ae0f281d504f5041e0838b50820304044f741078852041c256416583ee2bcc4e3415f90d22bbc3ee40e18e2e0382072cb5108de024407241559d06049a089cb5107521bac24584f5040a044c13c414b96922d440c581170d120dfa093c35706cd042e5aa8615096e042c05c411b8faa169a08cc68305ee04d2089c37d155d042e5e086f105d9026e6d589d28017) (q (ReplayFast.packedGroup 6 0x8646768d5f028203144f48a771d062d4421e8ee11d9a078c1a58185142a05547768f03047a0d54216865700723d74190810d0aee3f147b880031ae613d47cc854302763c2c47788930016025c1ec8cd91efe221c50386690572018431c83311f22018c01f8f87010203fc07d406b96a62c545aa8015113a000c5a480470aee3f147b88ee1097a12ec2af812110423e64084888f01c6156401d80ab10e2001c1988f0b057201aa088cb51087a3b3410c8f5d1ee22d4c29d8dc111420cc46d582b913a60a9c31480970d9a3dfc3178669058e089409480fd1e1618ca086cb5316aa005401c8f5d1f8a3dc40018ee10b360cc47cc82b9054e025c1ec8f7f110e19a478586391f2203f624580cf12de3e1c7c489f31146153c2a8820b104e001c15b86bc81bf29dc7418330818f0dec4cc884e818b33b46b98a7481270b0c04940b78e9a00ba02ac055169102d6513800316a211bc5aa8b490afa0eb402487250c12029402280d7011a200c0f681910bba174c08f83eb04f20a8c00288e30bf21c2426c8a8c814b222434e409396a20eb45a48577008e1754012803b01be0bcc203874d042a082c07e807881131a8c1ee406d9b56060a01fc063169215dc4a882b70d02213c08680ab03160d12013c88b079100865a8843d1d9a3dc45a986291d0a049c7768f03112604bc15c88871f320f6200cc255004d004e5a8843d1d9a39ec7b88b531dc2002c53b80190fda055421a809280172d4421e8ee11d9a39ec187833306220d2c3228409030a28541aa842d0cae197c6e08ced1ee22d4c0ba89e914ee3a0c0aa8eed1e06224c0b083d910ba221c2e8811080072d4c5a3871710d2000c228838b001602fc4fe85dd15de2bac5a38717074a281c3a1868311c608b4151822f0fb20312005c02116aa2d2400180390aee2d1c38b88691eba297c228888b1bd6335c1878d731af602dc1a582191abe05d44f48961142a09141c58b51087a3b3400581231f8a004c7478ee1140e148c329842d0cae00fc0d682b51f3201b45aa8b491bd60c3c6b98d7b016e0d2c10c8d5f02ea27a44b08a15048a0e2c5a8843d1dc201bc044406d816a3dc40638e7b014a3c2c037808e807f1c5c43488e30d8600e47ae8a5f08a2222c122838b16a210f47668fc51dc2100c1b6803f14d2255c7cc806f06e6277c03640c79eba2d4421e8ecd123e29c47768f0306423e647ae8f710cca18e47c88f7f012e0a9c15c86db1d2e01bc74140b591c62d1c5038f8914d2044c01f81c714ba252a052c71716a2281c45f88e305462c5422d87d90f0e1ac43b6842713be0ecc4a48a5d04c213644ab890502be0a2a044c0391eba0e2c7668fc5157a00fc25e8a5b01323e24036cf711e16023a028c649016a1ac425d817880432d545a480030aee2d1c38b8869093e297c228888b1bd6335c1878d731af602dc1a582191abe05d44f48961142a0e2c5a8800b056e004c50388e30e2a0e4c3fa81c5117e01843428113011201440368b89102a0bfc0108387018e100a036c71716aa21a4228800b1116297c5a48577140e022424f88e300c20e2c5a888bf162a0adc6f58a7700da00844858993101e0bfc4fe838715de2bac20d80f111f501b638b886908a2002c4458a5f0072238c1c58b511eba091421e8ecd1f8a3b84201836d007e255c7cc837313be3c2c0478f7080a32d2405280211216202c0368050818f076406340a59692100c1b680c714861ad4036c69f00d90226471851d157a00fc25e8a490a86069201fc8e306ea010c5778156806b202c2fb400396aa004c0018b470e2e21a4503802d0231000e0a18003168e1c5c5aa801511c612dc1d68b490d96250c29b818706c60d7c044811705461a7c1fd40039ae62d1c38b8b55002a004c4348451140e238c0308b491bd612dc2bb83011f3202e42b48003168e1c5c4348af50e5a1c444be86790d9e114c0fd88c9099a07bc0fe803e8007000c08585ef102602bc0c6822c80072d1c38b8b551692281c47183ad0baa15dc0018ecd002a12dc1808b151ee210f477085231d1e335c1878d7b016e0d2c10c8d5f02ea27a44b083330c8a285419386531cf6247c387865710d2370453b8e831d2e1b6c0bb82b9054e0ca433280351eba28f4165811513521b2416781cf0e2a299c0b24035969214ec21e8cd71abe086477080971efe3e44285840b006a02920c6ca210f55000e5a388691f0e3e240898551000619fc44c837f0319026e163862f01361b32089c879104e044a01ac2c70c5e00d4366411396922d1c21a8879042a1b240e9868500d900d60ba86291b56274a009cb470e2e004c01a80bf0eba2d1c20186c3074900d65aa84b70026166c5a3871710d20f0c1a087b9074a281c3618119006a014c1398859046624ac39a40538c2a1c2a009cb55168e2d240ce859b10d2114415b838b16a2357c38b8deb093e2c540e583030d3e044c785806300723d7458a8f9907162d4421e8ecd1f8a335c1878d731af602dc1a5821902ea27a44b083330c8a28541938b550b362d1c38b8ee1140e004c73d8355085a195c32f81a303ba014c32480da834714ec53b8dc11eba2d4421e8ecd02ea3b8473d8e8302aa3bb47818893012e1eb47b28887057229043148dab13a5004e14a8b5110ee03ac17d84bd0242068c45488f30025068e4f7893b12821782089c0630b36) (ReplayFast.packedGroup 6 0x3c2c041802b1aba097466c849b001500ee15c8748805f001c5a9800f962a2bd40658a470302219c4be89ff0eba21b41b686e9027a1b1c30686170352202c0b987c5100d001e6f5853b1b8233b40f183330c8e39ec204801316a62c547b88ee11692357c10c81410696061450a8355000e2d44766843d085a195c06289e914ee05547768f03001e0ea41d6864906563c2c7ae88930642025c021400f800e2d4421e8ee11d9a37ac67681e31abe05041a58185142a39ec5a482190006004c06289e914ee05547768f031d0614ec6e083330c8e10241aa842d0cae2d542bb8f7116a6003c0038b51087a3b847668deb19da078c6af81410696061450a8e7b169208640018013018a27a453b81551dda3c0c741853b1b820ccc323840906aa10b432b8b5516a63dc4006802f1e16224c1948f9905be0cc415c888705e23dfc33483c50c6618bc36686291b56274a007cfc500723d741908111007e3c2c44980971f321c641f68f871f12221c2a782b900760cc400782d500c6124c06440439f8a20844fe8f991492291c5778aeb0e32238c4368a6902d627aa01fcfc50006004c5a8843d1d9a3dc45a98b55036a03f41988f99028900be5a885d5004a2d24023848b019e117c50880f5005d001e5aa8b490aee004c5a98b1515ea034c06584bd1492291c25285690b1605a417e8af5019612f45aa8b490aee000c44e897d13fe21b4507838500620efc23180cf12de00fc5a4820701ba011c2bb83df07c20be402689f100e2001a01fc11d098a0a8c092815b02ba00ec0e880e880272d4c5aa8015002600fc002cb550aea222458a8003113a00d41c18b511692028c002864912d60a5c25e80270f5d001658a889d16a20c5c5a4804901ae15d4022846f0a3601ec07f8ae713fa001414c8a4903ee28ec4768a2702f900fe0098b5316aa005458a8725113a2d4401f8a270cc500fe5aa8b53162a004c0138015113a2d441c188890a422fec001804701461d34392803f097a04843d38a0908be0ba201fcb53162a2d5400a889d16a210f47708ecd1bd614ec6e080130c12336418783330c8e39ec2048383111214845fd82a90696061450a8355085a195c5a4821900723e646af886b0e4a297c7ae8fc51ee204ec18488ef1e16066432f8d7302ea27a453b81551dda3c0c44980971efe19a431c8f91010e20ba013c51d0b360962010cb510d761ea43d3401396a62d5400a80030042004c2ba8034802700840a88deb19da078c6b98d7b07e60d2c0c28a151cf60d545a9818100061e8c5aa801500723d747e28b151dc222743ae8b511d9a07dc21e842d1f32100c32b802707523c2c32f802b19b21ec40b68a7700263a0c0aa8d5d1dda00fc781810c807f2d4c58a8b55002a22745a8802707523c2c010875d030207dc20187290cc60eac374888b10a60e1452f827f104212f401c86bb1f320a340a88deb19da078c6b98d7b07e60d2c0c28a151cf60d5400187a31eba3f147b882190276036c4778cd9034a06e412e8a77105e0fdc03180bd05f2031a01ac18110ce2c5444e875d16a207dc23782fb104227f435d840307c612f41868729054623640c880350dd100ae471838c804f00843ae8b5316aa00540c081f708061ca452f81511bd633b40f18d731af60fcc1a58185142a39ec1aa8b15113a3b342168ee116a210f432b80390d76000c3d18f5d004a009c2cd8e8f0a46238c28b891f0eaa29c411380f71dda336478181b9064229dc741810c804f00843ae8b5316aa00540c081f708061ca43748853070a297c44f827f13fa2bac41084bd02a237ac67681e31ae635ec1f9834b030a285473d8355162a2274766842d1dc22d4421e865700721aec7cc828d10ce000c7ae8fc51ee2009c01284f5018e04ec0a6802b006209d435487a7033e0822013cd5d004e3c2c01f8b5310f2228c3f68755102e03e4005403f807e197c53b801307ee33640318a070d0601d201fcdab1b69009e0128b51019e110c013820b14d61e9c471806500c62a943008373095e02a2010cdeb19da078c6af81410696061450a823d16a62d5400a8039007e36ac6da8a7706362d2410c8f5d162a14ec6e08ee1113a03145a88ecd13a610f421686290cae3a140938eed1e060c84086802116aa12e4035402196a62c545aa8015113a2d2429d8b55002a3f146f58ee110ee0c247858020807f37ac6af8b4904322d4c5aa801500723d747e28b15113a2d4401f83a90c923c2c06d8f9919b235cc005403f9cf637ac5a4821919da357c0a080c513d229dc7418b53162a2d5400a889d16a210f47708ecd03c60d2c0c28a1502aa3bb4781823d06aa10b432b80391eba0c840018fc5022201ac086803f10d233641848f0b1f3235cc005403f96a62c545aa8015113a39ec6f58b49043233b46af8141018a27a453b8e8316a210f47708ecd03c60d2c0c28a1502aa3bb4781823d06aa10b432b80391eba0c8408685771f8a00fc15b845119b23e642a18f0b1ae6002a01fcee116aa37ac00180151f8a2d4c01c8b49162a22746af80c51cf60864676814113d229dc7418b51087a3b340f1834b030a28540aa8eed1e0608f41aa842d0cae3d7419081110aee00fc06887290e56100c1b683b103ee27944ee804306ea038c140879f15de00ec02f813300ca21940788372807f2d4c58a8b55002a227473d8deb1692))) (q (ReplayFast.packedGroup 6 0x447cc88e31eba1e8c7b88b551dc210f400980171d9a3f14216865700163c2c32f801916a600443ae818103ed006611680190432001400189b719da00741f98f5d0016005c00887a311c608b466c8b531e163f142918e8f1bd639ec0f183330696191420486531f320a347b88865104206040dc8a4710da35cc4b08a5f0a320cb450a882f00da0fda00cccd91aba0c644b08a15000e3bb47818893012e0f647bf88870cd20ae431c83311f223a0c7c38f89153e153c6b98018801f003c5a8400b887a3b840028003136e148c7478deb1cf633b40f18333003a0fcc1a586450812194c5aa8b5300263b342168657002e3f140088f991eba02bc7b880cf0916006c1d4896f13e6002c358802316aa0014001823b0c1602bc16180cf029e056c00d802908be2d4c00980170d620f1c0c78577104212f40a383b70a9607c2011c0251aba089c06289e912c228540038eed1e060c8433286391f223dfc04b82a705720cc47418dab0305007667681e31ae635ea00bcb55000600145a989b700263b340088f9911c6148c73d8f5d1d1e33b40f180af05861e8c7b88deb002a0eb400685d5047602fc2728d73004a03047858083045a35ec6d58227071233641f981ab1b6a28e4107805700ba0cb450a865313e602240c18007085a0534741817f1aba0cc4061835080270e2c4be89ff002a003411d82e280232d4c0088b4900262d44141800d16aa005400284b7034215dc00f8562802700140018b5316aa011c00e8011002600e2008c00316aa011c5a980171bd633b40f18d5f02820d2c00180111b5628e450a812b169208640028db5018a060c5aa803d0aee011c7ae89b705863dc45a98ee1087a11bc17d801d1d9a004c7e280231e160144013875516923e1c4f986890416085426f8078804f3e640474017803a2d42008cb550006011c5a98027000600146d5843d1bd633b40f183331abe05041a586451cf610244db8e8f0a46194c5a48f5d04323b8406289e912c2285448f870f0cae060c741833102ee0c8400288e316922d4c770801105720a9c5aa8003000a2d4c5a488e30022004c7e2802b16aa000c0028b531692238c00880131f8a3dc400b8f991e160fe2015c23b1e16221c7cc83ec804f00745a84023802e08ea00ec0050006238c1c5897d13fe06ec006841d13d9005e5a48577008e02bc161845f0752112c22a801b0c1608c41e389cd0ed200a415181030bba06dc294401396921304045809280230e2c4be89ff001a042c4f6400b93ce02fa003ce7b1d1e148c3894005800e00144338382800b002c002801116a20eb45a980070026002c02a800d16aa2d24001857d014a02d404685990b6e0c1a002c007000a2d4a008c00b16a6001c392800512fa289c00e400b80162d545a48b53000e004c58a80030e4a0e0c0138a5f014a21ac3928b5116aa2d240018577039a1d342b4847506fe12f425b88ef12d61db43d385d91412117c17e84d513de066400881eb14520f2c1338a008017104c003c01316a62c540018b55000e002c3ae8867030207dc2ba8035001a064c25b86e9040207a40278031026a005c363860d101621f200bcb5105660bec35d83ad01de0f8c40588d880172d4c0038b550006004c00580171692008c7cc8b51087a3b846f58ced03c6357c0a0834b030a28547668219018a27a453b80671dda3c0c324812b063610b432b857d0a7637040238dab13a618a4742812f05720a9c194802b1f8a00e41f68f5d110e00fc785402b96a211bc0a580e48047004c0758006802f000c5a8846f16aa2d242be803d162a021417d86bb07c6024404a8559009a00da005c003000e2d545a98b1515ea25f444e805903260682003cdeb0a76370467681e30666191c73d840900061e8c0098f7116a6001c0c08d731af60fcc1a5802f16a21d7414681f702ca3d7400b83a9075a3c2c7e289fd0806002c5758f990e52297c47188650a3200ac417849b19b2040419d401796a6001c0c08003002600bc5a8875d02ca3d7458a81f70d7637ac29d8dc119da078c19986471cf610246b98d7b07e60d2c0c28a1506aa3b342168ee1087a195c3d18f71004a010c0178b5116a62c5400381810006004c3ae81f70d7600940b28f5d051a37ac29d8dc119da078c19986471cf610246b98d7b07e60d2c0c28a1506aa3b342168ee1087a195c43387a31ee22d540068a5f0dd2214c1c285ad1f32222c0118f99096e2d440fb853b1b8233b40f183330c8e39ec2048d731af60fcc1a58185142a0d54766842d087a195c02980fd005a033c22f810f1d1e09dc40b820b05b2148c471891f04fe227c113828514e219d41b58eed0312067c78185a10642005c3328e8306620ae415380971efe3e44285840b062a273c2748f8d1ef63d9404d87b114ea33640598d5c80473c2c32f803b16aa12dc001802516a2166c45084a907b60d8403181cb060615cc018820514d608743aa87a7021201a4110809f050e008a01dce8f0a46238c28b8519123e08b43aa882f14e2336411386651dda04047818a7711263a0c04b83311efe00ea021cfc508063e64394889f14be002c747852311c6145c48f875514e2228c11380f71dda33640a2810101bd002e0038013005e2d4c0c0875d03ee100c39486e911162d5441084bd1f3227f45758fc502ca3d741468d731bd61c2c37f83db0a56) (q (ReplayFast.packedGroup 5 0x140088b51001600040038b530006003c09b87bb0f721c9405f86a10dd227f45778aeb075e289c392800911c60f241a4837312121d3c46c8228800b002c433800516aa000c00080110e4a1acc00383390b3604dc3dd8b5308ea004c5a882fb0b3611bc1d486110c16016c0834013944e020a008c00b000204dc3dd87b9000e2d4c5aa811b0faa005414b80ba80170044009800700022d4c3928a2711c6005c00087250d4200444718a27002606c45a98009001628f4579800700062d5400a826506ea00641e4819905d20dcc2238909121e1a440fa8a58802f005c005801a802f0ba41ea890100660dca008c01316aa000c0058b5115e62d4c51e809d000a04e4008400b80160002009c0010e4a37ac6af87e3000e000c6d581ab0002005c1548a39142a1a847858b551692011c7ae812b1ee22d4c0028ee10016004c5a88ecd1f8a10f47cc801d16a20bec23780490afa0ce40a4836f02620d0a00ec00907aa289c17488e319b210544fd882f1ae6023c0ba806e802f005c00d800b0001006e5aa8003000e00645a48b5105f603344ad83a9067e011c0008b53144e238c1b980ad03be2604032819709761664357804080332d245a882fb019a0ea4230857d0092084c308860b00321f442ec851b0546175c1fd80f30d5100661c3839f0259005e00380030002002c050400780021c9400387cd0001001e0038b5316aa000c000800b000a004c01c4011969215dc0238b510b36029c0a98279077a009424884830bae176c03e40079bd639ec6af87e306660004154834b0c8a102439286a1169208647b88b53000a000c5aa8ee11eba002c5a88ecd087a004c7e280090a46289c47180110cc6005c7478653085a195c00380030002002c5a888e30e4a004451386630031001e78583d5082a066432f8cd91f3220bc6b9866502ea18e44f48f9112c23dfc50a8097000e1c9a00cc005003e2d540018001002e289c5a88b49008e1c945a98b15014a1d341bf87a700421db44c984bd14920e5c1b68099089607640bd40178eaa2d445a480470b36005c3f381530f4e09e42eb85db060a0bd41978491070221fc24e401796a22d24023845f07521d5455d80d880272d445a485770e4a005425b83ad0baa039c4718025002202dc35480a316e60a8408585690fce058c56a883514f50046504845f05d1002e39281e0800300445a980130022001400189b716a62d540008b55001615d4001801116a6003c01a400196a20e2c00680010dd204d440a860c80271d740b8400f800a2d5400a8072801700445a9800f000a000c4db85231d1e37ac73d8ced03c60ccc00e83f306961914204865316a6) (ReplayFast.packedGroup 4 0xb4d00062d3c5a380e10001000e5a78003169500065a68b4f00022d2a001c00308260004001897316a6169c5aa8001143e000c4b988bd0c2a00145a988cd047e007c15e8474800b2d5425b800116a6233450f800312e62c7412d80071692238c52a80cf0c2a1c2c04c83090172253c15e8449000a0daa003cb550002287c00184b712e6001c45e861501da2d4c4668b1d04b6002447189ff119a287c0074007800600043658a5480070004001800b16a9000e5a880031692238c5aa80470aee2d4c00088cd143e262402586b108e6001c006851f02de256c53683c68007000c43383828007000c00882c300c6124c057884e80232d4c00089891626000c0318b550b36002c3ae800710a6124c42780b10832004400a83db0e1623bc16d401181aa27f43fc86e6800f26243948006801b07244f58007801a0352001c00100062c5c42f875d000e1ca41b68b52800f0004001898911362bac50f88e3051a066c3748a5f13f6222c5a988cd0209000e001800d16a5000e5aa8015000226245a88217143e238c136847310a60b6c1da802d16a623340258181000e01fc0ca82d90dca19d4142819f06d6000a007c4db0e6e087c0e1400b896e01da004c13f1699001e0ac80570265001658e816680070dcc18e894e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000800a000008440000000000000000060008000000410040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000800a000008440000000000000000060008000000410040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000800a000008440000000000000000060008000000410040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 58, 87, 101, 102, 174, 178, 183, 205, 207, 219, 234, 243, 250] 0x40804000800a000008440000000000000000060008000000410040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
