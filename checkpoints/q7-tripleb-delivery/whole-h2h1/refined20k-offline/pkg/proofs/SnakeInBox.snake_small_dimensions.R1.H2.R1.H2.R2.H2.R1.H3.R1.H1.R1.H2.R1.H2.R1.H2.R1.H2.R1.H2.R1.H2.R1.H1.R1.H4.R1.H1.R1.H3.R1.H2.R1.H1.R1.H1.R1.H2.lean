import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ba354668c5)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3346288d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12581a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd2d9e33a)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1101e9)) (.fork (leaf 0x1021e42c839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa25449815) (leaf 0x143856))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe05b924c)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe618c29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10e1ed)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5d03a)) (.fork (leaf 0x1161a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11b806)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd65a5348)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0xda19431825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644a889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c668cb)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c147) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc34867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12789e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd159b244)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x73066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b869) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdedb624c)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce19c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7e881)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x120890)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c124e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678c7)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043c871) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de39c63867)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdb5af24a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19623445883) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122894)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1141d9)) (.fork (leaf 0x10716f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10415f) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4c821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb8569236)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15222414809)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc8589310)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe3dc024e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0xca18c22825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35462895)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c32849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb6565234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e434859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdf5b736c)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba56d236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda1341680d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xca58d240)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x20238440861)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12589a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x106605408))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b9370)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x129822))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x10f1ed)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122814)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346584d)) (.fork (leaf 0xee1bc33863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb7d68236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124818)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0xea19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba36c668cb)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4f01e)) (.fork (leaf 0x15a29451825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5d64234)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10317b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd1d9c244)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x79072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43b839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x110619268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7c881)) (.fork (leaf 0x1101a1) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3182b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x108153) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe45c1380)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10813f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x107147) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4748b1)) (.fork (leaf 0x10d18f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12781e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6d05a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b875) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e638c59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10815f) (leaf 0x12689c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120810)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e22c457891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39833) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1be36c678cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6384f)) (.fork (leaf 0xd219c32829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5b036)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb6d66234)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd259d338)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1021e434839) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdfdb824c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3446684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x16629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbbd702de)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd9dac248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e628e8a5a85cb0b941708288886f107421280ab089a0a321e5c2e9079510d60ad843a8867296c38b843193da276a216ca4f029e08ea214c6610dad109e14b86490d12190a209c8af160e22b2207ca091151102642c8b0510b9101e493892905150f864348863051d0f7e5048a5a87bb0fdc1edc5510a310f662a98a4e87a322dc1e843d591e223ac533437986f2226c1e8c8bb051d0f2e17382888777293c2a8809904610ec633089290c850eae3708aeb0db50e66083810905190e16527823b153e08da1bdc099149d0de652a88970452226a1b1ca4907860214069436186ee0dd414442f585ea295a1afc3d111c6295a1aec34f06aa0a321adcee71ded0b3e1678d3c86b30b3c69d434b859e34e21a4c2cf1a6d0d1e1678d3481d303a4625434581d231221a1c0e9188d0d060748c44867f03a462142b9857230f219ec2b918750cee15c8c38866f0ae461b4335857230d2161c2c3183d0cce1618c1c86630b0c60d432f85863062195c2c3182d0c9e16e8bbc864b0b745dd432385ba2ee218fc2dd176d0c3e0e18b9a85af0b5c5c5430d85ae2e2216cc2d916f90bc616c8b7a859b2db417882cd16bd0c261788b5a860b290c3ec42c5948a0b12181c8f314ad0c0652b88df161e238a17fca5914120bf63fb894885ef295c17ac8fd11b90b7e3708adb0dbd0b6e32d86de85ab1b9432686b885a703f452542cf9a62000469942cb810a01f2164c92b125a0a2a0cac1950d750156189805506350b0e609829718290ae66188c3302bb19a4527815d14b107366108a97184503a661f829b188103865f380e117d1002e0058bf917ce2fa40e6800b05a20b745fc80e9175a2ef45e7800b17f62f5c5f041cd97822a3c5e140e997d22f9c5d18a8b1749002e17a80e905ba2efc1688bb105b62e8416b8b91039a0b0c16482cb059e0ae40058ef51de62c82005c00b165d0ae615c8b3c859f0b4c5a342cb859e2d52164c2cb16c90b0e1618b74839b0b545c140e985ba0b440e182d705b22f4c5ea8bc117862ef45d68baf17462e945ce8b8b16fa03a416682c916ba2d7c5ac8b4d039a2d2a074cb6d16ce2da407482de85eb2f5c5f242f185e22d241498b4a85e30b245a642df8c4a292a16ecbb305322ed2168c1c305b62e7a0e1c2dd05be0b4416682c916de2dc45b48b5d16be2d645a681c316950b7e16c8b7e85bb0b5c5c642db85b60b6416a8b8085b70b5c5c742d996ee000c5bc42d7970a0a545c342d585860b445b942c385960b0c5b142cb859e0b2c5a942cf85a60b3c5a242d385a60b547798ef1163d0b560058b2c85a70ae459d42d185860b345b042c385960b0c5a842cb859e0b2c5a142cf859e0b447788eef16390b460058b2a859f0ae459c42cd85860b245a742c385960b0c5a042cb85960b347778eed16350b360058b2885970ae459b42c985862cfc16482cb1dd63ba458b42cb80162c92164c2b916650b0e16182c91dda3bac58c42c980162c9a161cb3505732914598400b94822c8a004c00915aa002a15ac00915a6002a155c00915a2002a151c009159e002a14fc0091586002a003c009155e002a002c00514ee001a14dc00514ea001a14cc00514e6001a001c00514e2001a000c00114de000a14bc00114da000a14ac00114d6000a149c00114d2000a147ca471486298a146ca4514822982145ca43148e297a144ca41148a2972143ca3300150a16514800a8507286c005425f938a002a12dc91b00150966406800684af202c00342559012001a115c807000d08a64028006844f200400342258ffe001a111c7fd000d08863e28002843b19d400342198ce2001a100c66f000d07fe335800683fb18fc00141ef8c0e001a0edc5d9000507662ea800683a3173400341cf8b96001a0e6c5a30005070e2d08002836f001c2cf8004836b001c2ce80048367001c2cd8004835b001c2cb80048357001c2ca80048353000c2c980008343000c2c880008323000c2c780008313000c2c68000830f000c2c5800082df000c2c4800082db00242c3800a82d715ec00441698af200220b3c561001105962ae800882c7156c00441618ab200220afc5570011055e2738008825f1394004412d89ba0022095c4db001104a61f08008824f0f7c004412587ba002208ac3db0011044e16e8004820b0b6c00240f785b2001207ac2d7000903ce16a800481e30b4c00240ef85a20012076c2cf000903ae166800481c70b2c00240c785360002060c299000102fe14b800081670a5400040b185260002057c16f000902b60b68004815705a400240a982ce0012053c165000902960b180048147058400240a182be001204fc12f000102760968000810f04ac000407f8252000203dc127000101e6092800080ef02cc002407581620012039c0af000901be056800480db02ac002406b81520012034c0a70009019e052800480cb028c002406381420012030c0790001017e03b800080bb01d4000405b80de001202cc06d0009015603480048063019c002402f80c60012016c061000900ae0188000805300bc000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19be0ce8a4c833f067c5264643852e190a11ac235149d08de11b8a4e846708cc5274291800e0a4211cc239149d19b646e8a568cd71ae452646698d662932333c2b5145d19960048a368cc7276452d465f8f12294232ec9e114b519664ee8a5a8c73276c52d40fb81f6292a07cc0f91495146e28d8a5a8bb70a542ed462b8c56292a317c62f149515fe3c28a5088af1e045284453801215fa198c45308ae2992191ca4d0d0a262c35b42d986620c8c6038c0917fe2ff45eb8a49021e292c5f38bed17b60b645e08bc30c37186c52b432386462f9c31c8a4917ae2f6c16c8bc101762f0a32acdf50ad637da328ca510f062bd43c3419983322932176c2ed05de0a22207c2bf057a103c52c464f94ae237458585908c9732043768c828b5b0fc4144447d80b600bc23e40ff81fe292a1d5c293102e16f42d642db8dca0b6a0ffc3ab03fe1ba41474641918e2334533463f80b20a3231ec9a312fa2c344ba45fb8bf62daa191c32317e1136e26d8eba8c77136c75c463986462fca2f5c5eb172d175e2eb8ba68c6f010402d83148c6b090c120828d055a167c18d4213841e2a641094633828602bc10846319b4a0d5c6d3462d9bea22f46fb46299202292a078c31301e20c52313cd1705723452312cce519923302311cda510d6369a307ca4901a62a34068460d91e623bc17183128c171ec43c046098c321e02303c7930f05181641888dc8c07056c2214601863629ec18b45ff949e08e4118844300ce16622fec159149d17964f589e714cd10fe158854108390f6e45c88b514cd0c961ed8a5a861f0ab4226842085bb1794168ca4901b629ec06b42c3856214cc20e42b98f6a29420e6c1470b01070e1db88bd14a903a61f6849d0839038621f8a5881bf0a4c2d640bd91ba295a005c1cd0bfa03a415c82d7185e0b0c192830f0016070c16882dd181e2ff46088bc117ae037c5e08bfd172602f452440df97362ebc0708bc317822ffc5fe8ba3174a037c3118a4a81c32ef45d58bbb17a22f840708bf4861f0c3c5e58bd717bd0c965eb832517c22fdc0058c108bfb17a462c41cd98da31ac2fe8c5b039a31722fec2d718560cf41a283338bd2315a16bc3330bfa0c8c5fb82d7064a2f8a2fecc0d06462fc45f38be918162ffc5488bfc86470b5c5eb8bde85b30b345e342d7859a0c3c5e642cd864617f42ff82d705b217ec16645ff8bd62e622fec5d7175117ee5b385c316d117e669180071a4917de6af80051ac117d652b8d6d106235ba2f8ca571c4e240c71245379d1612c474644db89b63adc29b8eb489b7136c52d45ef9dae0ad476c43279dbe00247704325861e2f4419385d705a22eb2187c3250bde17ac18745ef8bae2eaa2f5cb93149202445ca45e9989a29443528c4e8bcf35443fc8d528bc3090c10785dd81122922118c231149d176652b828b10462372131ccd504c6335a2ebcba301362e922eacd9f1b6636d46d28da71b322afc6c745d3851e174614c828c8b9f25f4588897683b31b6c0ff81d9051d173644e8a5483ff1b5c0ff86da8b970dcc1b4828c8b93293c0a9858e8b8f276452d423b8476293a28fc51f14b5171652d8a09123e27622e0c6b5149916ee3478a508b3f08fc1208245051a0d942cf8a648b6b077c0f082888b5f0c6c02a8425083a0414055828c84d71e6c1358a4c8b5703ac14645a98932128453245a78f261e5c5248a4d008603522d2ca6504ee08fc11b45a38fee22c209fc241027e084a2d0c399051a00fc06e459f89320d9c18d459d904a20ac145459b893e0fbc20e4599889a113c1464403880a100c144459786ba0c522cac89714a9164e29983ed0a4912164588485115116464718a568b1f090411c458d846208dc051858b84860a322c4c08f01a5161e13787828b0b232c468828e8b07239c52b4581841a2a14108457d828212222bdc44f0282108a2bcc445153a10fa2bbca570c3a23722bac7030e02299a2b8ca51099e0a2c34387888adf2064145456d94ae206446f44db9d6a3adc26d89ef14a915ae46288c1051d15a649189210515158e6438c9c8ac333541238cd68abf1f5444e455d91622b7c45541018202292a2adca510d021e2a2acc89f14a911be1f6846e88f71fdc4d8847a89df0f9c2774557929a2c144a8454b8cc2252229fce9f05463a82242c1ef090914f67358e6d12b62574147453b9496040e13d81028a3b040c5254515851e1f5c44f44139202104a07eca4b151203f204dc09b0bf2292a289cdc71bb91446718829f1c65141e4d5898089f33b0427c45059582148226bc3ed0a350b1e26b82c689a7134c76544f989a63b22278c3e709cd13be299852289db253c52c44eb94061edc51b4219949a1ad410c86b289ab282426a44e794b6154423744e5935625e2271c6e70dd6299a26fc2a309bd138673584511cd9137e24b8449096a13a226eca4d0d7e1b2435a44db9d6a150c75b44d990be2b6c42e44d58fee22a2269cec505563b1a267c7290e4e0a2a264ca57102611b2261c8fd115d12ee3428980897321944338a66896f29343598aef0d6112ae4fd8a0514cd12262108ab5084511be52d81e308dd121612c828e88fb056c26081be88f7215c584885488ef2944346878886f30de452a446f8a6a1482236ca5711fa239a235c7b10f09111e4c58685135620544bc443d8556158a04dc09b149d) (ReplayFast.packedGroup 6 0xa9c3bf81988f031a5c349828a8eff05e414445578aae29620ecc85510b208940ec477d8d161a1c14540df8b62037a3bac3eb07d20a22200c92f14b610044928a588ee71a644d589748edb0c5455983188a87150c29986588ed70a242da81308ed30ae434e45ad8a8618e21f7c3ef0b59162652482690b1109f613a827d14c91ac63d387910d6113be2778a5a8ecf14643b2c1ed03d60a223b1ca4904d2020c069476180761d5a3afc2b908ad09ce139869c8ebb05541f14197949a12bc0a28197154206623adc1c1038a0a323acc08f07491d5e15884af062515e62bc8a588eab2934134813903311d4e01c817f0ce5176e30885da8ea3023c52a474f94ae1d36417866c878b23cc1e28a548e9723cc4778a49094a010c18a474994a21a043c9865e8e8f292406d8a8701a91d160ac843a8e87022c06b45eb9cde17aa39fce4b1cc11cf67258e5c8697390470e834a8e6f37e470546d99ba237aa369cdd11bc91b3e6d58dbe8d9b0c7c6ca46c99afe36522fccd7f1b3517d62fc85f48d8f336c67846c399b633da2d2c5a519891afe6578cc48d7732bc665453f8a7e3272195c32b18f1189e6308c788c0f0cac63945f798c231ca2f3c5e70db2379a2f3c5e70da6374a2f3c3470d9e37021a3c33b0c4e36b219dc31f0bee365a18fc5e7063e0cec1a38d468bcf179c6c0431f8bde0c7c3668d088bdf17a43648cf28bd3174c3638cdc8ba716943618cc68b4b169435f8cb08b4b14fc35d8c9e8a572aa42988a4f0a56169229fc33f0bd2322219fc32b067e31d2165c29500260d84165432b866a0cac631418194a205dc0c08607149900ce007800d0526014c172803287a7243c1e9453786e621c443b83690ba50c264dc87e0859b0b345f683090bde301219ac2cd066a14fc5f744db8a6e136a371c6e309b51bce29b86f28e671b8c37947319cd239ea397ce671cf51cb67348e788e57399c73c47259c8e3952391ce150bad1c866f98e068e3f37c4703471d9be6381238dcdf11c091c566e38dde8e1b36846db470b9b4636da384cda31b711c1e1a48d8a859f33f4167470399fe0b3a380ccd119cd1bf66698ce88df7329c65d400b8016325237bc00b19250b3637b82cd17911bde5e28bdc864f3b3c19343459d9a0c9a19ececf1da50cce7668ed285af0b5c63e430d85ae31ea005c2d7001631fa16cc30d18c90b5e37b8333068a0cf416c82d718591bde1868c688deb0c3463343279da20c9a269cec309a5136e75984da8de73ac426d463b9d5e18ea375cead0c7514de74485368dc73a1c29b45fb9d0a17ea370ce830bf517ae74085ea8be339fc2f545d79c46175a1acce2106b1144670f85110be238aa288c5111c6d1b666e786d39b7a1b3e6d486279b2617de2f38d7c869335341a443439a960d0a1a0cd49068117d66a2833a8bcf0d1c2fa85f71a86179c6aa45f78bee358a2fac5f51ae10b3e68882ce866f343419b432f9a160cba2fccd07063d0d1e36683470bf234143138d188bf317e469346cd99de1b2666c86c799861b0e65686bf99361aee64285e998e20cfe1958c5e866b300c184432b8bde17a419f8335184a300419545e98bd231422f7cbeb0a7f2f145ec42f196b20bc21adcb5705e10c9e1ad83270bde3b72193c3271dc90d6e1ad853f0bde3b6a29fc3271dc514de29f8e9d0a6e3a4a29fc53f1d4d17ee2fd8e9b0a6e3a422fdc53f1d4917ae2f58e990a6e3a3a2f5c53f1d45175e2eb85f11c5d175e2888e3a86b30d642f88e2c86b3144471c434b869617c4714434b8a2238d21a4c3490696179c6ae434b8bee35aa1a4c5f51af10d0e1a183490bce356a1a4c5f71ad10d0e2fa8d7686830d041a185e71ab10d0e2fb8d66868317d46ba433b86760d042f38d56868317dc6b2433b8bea35ca167c2cf0676189c690433b8bf234ba19bc359066e189c68f43378bf234b2197c34b065e189c68e432f8bf234aa18fc349063e189c68d431f8bf234a2186c30d06860b64614833a861b17a462a430986120d0419b832f184d0c262f48c5285e30c7c2eb85eb061a0bc418485fa8d73011452445ab9c3638642d58e19078a386a2d5c30314a9167e121859e853b000418d80550b560a722a9c5510aa6168c52c458d8b1a293a098c29702fa055409846b78002208c3f787ce80fb0a54041807c8c1329443d886088d6b0a5c1f5813b02611ace14a80b7013201f22bec44f0af9163e527814f0b1d00260048a3689d7282452c8a0f086a293a1eec00909d50b5616a8a4c85d70bac17b43b1852e0ec20cec3dd14b5066e526819b1526067207ec0fd02011ac63c28a50816b0a6405a45218a42296a28cc51914b5148e2918a5a887710ec52c46af8d7629321d2c3a514a91ab600087ce8d57252c52c46a992a62962353c94d14b11a961558a228d470014407469f929229622b9c95114b10ad615a857281af035c524469d8f0e294234ac78314a11a4644e8a548d1f226452a468980020a7233ec89b14a919ee4738a568cf3237c52b467791c2295a1f1c29702610e8e1d18a54874f0e9c52a43a9875229521d6c3ad14a90a7e14f83e28ceb0a5403e40d181a2292206dc0db1491034e0698a4881ab035452440d981b22922339c293006511162228a588887110c52c4441888229620b8c29b02e113a615184e88ce3066c5264071800601c20cbc1971499))) (q (ReplayFast.packedGroup 6 0x29542e68091024e1c4c4f685fd14a2188430c8127027a294430f82970c3a0a2c52a841d07c60acc0bc8a4d0e920ae452788bd04621d140b245cd94b2294430c8a4b1492188452a813d0846107408985990566113c1cc88bd118a17320b2c5590136235c457412794b2292c524813d0846082c08981650b32113c224826507322994093803f102123161e28481807e2042215c3c50b2904ae52888ad0aca159c27a85090a1e120423f8469025610ac52b8a490122187c14b861d0516101c46288bd14a923162af88dd078a23642d782b30fe61ab2215ca59027a10aa095ca51118a04aa46ec691056604f420e455f94aa23bc2af442b87c610ac211422180060a3a095ca57052e18645258a490c42295445e812b026e23741f1412b851a0e6401f82d101b2049c0958a57078a187c30e828b14aa27b42ac822108d904ae132813d041a108c0b3812a91c703cc07b860091c30ac42d748df8fe61ab246ec0a50845236e52b82f711fa234641485d8915b1274284850f115911ee47e847a919f18843e888c6846b293c11c8a890469233631087d110a5232e134820a91930f0c3c547f5827a10723a2c7f30fea1d1452c48c7949200fc1e180d8918b03cc089842491670f0c44448ad915a01ec16148ad916604f41f1474f94ae19b43a788ac9183294438987930ca11fc64d187f0916701e416148ad905a133a3f8c81d0fe122ae4c58980914f09bc10548a584f6293a17fc9b105fd168e47e85a291471a0423548a18296293a44fc6210fa2036a44ec0790262293a338c6210fa219c244dc6191495225e5048896913328244f147d18c321f44524489794b2216c527467194921e4c3cb8a4d007a035230dc7930f2e19c20a4c13502920f8a05dc0bb0c36292a44aca0913c5224e6c78daf1b62188c6bd86c8911b296c3e3865883bb034c03580d483af320464181d703ba0a32444c2b1093a0c4a443c199014e19c2440c20b0152083a317c5bf0c5d21ee085810d14c921e6089828c8f0f1ec43c34873904e202a26bca5b0a66135a437c49d087d0cd61668335021e2f9a436c5350fbd203615c823886330c4455d83189017241c30c866c8e4703f440886f5878a243c33d446b8c3211aa371c29b051d0d6e1ad86e28b5716ac391434b901a16ac1a545eb86b617aa2f8c35b0be114462d585108beb202c37a431f8f7a17d2178c80b0f7a0bc418f8d9a86831ef41a045e990160bc42f48cf686871ef41a147078f7a1c1a186c80b06190b6640582d886570bc4405832a85af202c16b433b90161ef4178833a8d9b0bc440587bd0d99169640582f10b49174e40582f10ba5179e17887bd1016179a1a3c2f110161ef41a38dbe8c0f0bc440586068bdf202c17885ee90cf0bc440585e919e114fe40582f10a7d0cfe40582f1067d0cd640582f106690b3640582f105991bee00586fa8e670d6c39944db86b6136a379c35b0de517ee1ad85fa8dc30d6c3704725901a1c921acc5ab06b1175e2d58e170bad218e4068e4290bb2034722485b82b20f8a018c1990062067a305c60b14a1216652c885782b608e23b8c56119c51dbe3b8876f051d1e363d886990f19214e06c8a7901ad21463478b010cf9065e526804304d2065a29bcda50a6e369a422c0390ed9210e15c8a4f03c60e12420ccd504c2335a160c2c1116120f652a808f0a820e8a41ac2f110160cfc325856290670c54415c35106a62992410c08f0122165240bc81f11de19e2408ca4901aa2a1406c4809828a20222c4ca4900860f0c2c44809808612bc0d1480789a61bac27c88088def023c524400b90161bdc4088c6f101e201c0054811861a002a407c1c718b5203671e84011c7d202e610814718450d6e4d58e9685e30bc435c835a90133b54193480785b20b5a402c4bf0929200e3258c5c900312fc21d4037949a00dc24f87fd828a0662024c049006a19ca268c4d1098225e2087cbff021e2ff2309c6130c2e0a2a191ca4d0dd21a14191405380a61ff2114c229044622c23ffc9ab10a91ff601b86728ff7130424a47f1931612ea3f4c7f712a91f9e15487e5857a1a2201dc03b0ce51f86056828c8fbf1544292464d949a1b9432682d515ae1aba24bc49714c90026502800884ab1b9414741ef9152095445881ef051d1f7673a8e7709c2396472f47d38fa61ab23edce5f1ce10b365eb82cc8fb3360c6cc46ff99021bfc64141c79902071c64147a990d21ea2070ca5901c22adc22143459c9a397a199c33306891f5e29a85248fa3042452545859bea16146fb47cf828a108a004c9a700111f364c589768f97025c05a47c990b22c0c42d47c79412155452c47ad88961eb23e2c8b103de22a23e1c39901a91916322864282432ffc5fe811b02420a323e0c64305151efe6f68e008f7b34fc1598d40857f0afc34442558fd222c412a885e825704ac53247bb87c20a3c3dcc7e910bd1ede4c2898914cd0c8e1918ae70b811ed63fb89a110bd1ebe0e1828c8f5b112453247ab996633223d4c7a7160616e44d5885a8f4f16e44d588588f4720dc26c47a18b7e11ea28ac3d1051e1fa4458437994aa0de41e885e30a291e7e29c851a8f3721d44398a668ab71e4c2ad478b894a010c1894789846a2a6c11b47878f261a043c645ad8a6616b23c2c45715e21a723c1ca4d094a05143c1817b03311e0e52684a5028a) (q (ReplayFast.packedGroup 6 0x180a165c00d05950b861fe82e08dc721c42e588770dc50eae2d883aa8443119c110485190a22952004c90b00111e163c28a508d0f1c3c32486870c850c1615983048c4f17d431347438e8629224a4ca4b012e03fa498c4b11261251e14b8288928b20bc416828a9287282432e494193da196249fc3f907f60a2249ec7130c7124ee52d84030a3524e62018688926f38441ac443394b624b421944b389660ad249aca4900720362499c2c90cc524c62248424925f1ba436e466793ea199a492c6530c89247620f8425028e12c433443f387e60fd414440bb81762922473ca4b01fe29fc08045ab8b561c92032c065149a0514473491b867e14fc2b181c718dd2466252882b08e52416482862d14a9245e4808590922b292c07f8a810a39244e0318067041d2446524808905a123de6fe881f90c638342884789812e293a051c0a314ad18a60108019149e162c04b87888bbb1e24527426b80de01dc107406b80d601cc10742558dd20952032ca510d1a142c27984fb14ae1774032826b11ee293c01080190b1602d404b862884d7294403b806904d50196528807300ca09ae107826b103d2426010801f0032162c3b7468381361a0a482cdf5077a37da481c021003e048452448f794ae19b441348e791ce293a479ca5711fa193a473c4f30a16008400c858b0b022922472cda506e2369a0b5c16b02d203fa471cda706da369239bcda5157e369a1a5c7370695237637f8536903f15fc15c82368adf207c2b748d98c3e18742b447b991fa1ee2468ca4b120e18aa456c6a1124625d2453ca59089e054c0704899851620b433642fd93420bf2429c8531491205e3d68119023e166207bc0f705190846105806d04211f966648cde866b29245eb83348f970b2441686ac8edf0e643e5458b8482162a3a8c5670aca20aa341c0b50486293a21dc43b01de110a170c375054a0b843f24641893a0ab4174863580720c4a198c10b021a0cc41cc449b94ae186431a44978936125a2b6ca5711de205c2b6828a8c6b295c480864e87571a0c1d5446b88d62942302ccd50ede335a284ca5711a219b2239c31715620c5222ec40711310aae45e843c853f12740954127893a238a048c0b701720a22043c13d0a1a143c28484f50ace15945288a57024e021c52480910556187414b861f05161274211845114b2101c239422188a2119452c828d12b60882048ca57093a294404887130c6a1d44527813d01d2108c2c082ad08ba118c11f828d14ca00fc1e0836b023e0a7c18a890f0c09024652b849d14a204f4074842305860ab4228846714aa0a3452c800312b6255c4ae8959051e19443cb88a701222a142cb87850f321e443d9864107aa237231bc0f10c6e0a3242ec85d1ca11e5e3c987970b2f29340bc85968ea3295c4eb8751115a187c15584cf08e51d4647787510bf922b652b856d0cf2207c26748a194b2130421d489794b213042214895893e29323a2c61f0c3a0a2a353c0f9151a03ea310c09b115117f61e288ef07511766528861f11b1021e09e80870a12143c2ec85fd123e29622ecc49107c5167e47e88a8810f295c5288297010e187c30e828b09ea0aac239c8230fda1ab2155c13d0b99021e52480870556295c47e40a39046202a043c0a3115a049c52885650ace13d4284850f0a1a04f447388c10b0211cc04383e30c42057452c8897112a1a9c3f984ce810f295c043848d0b3e0f14180447394ae29441d388ef0ada133c4f1889708e610721d3ca55075a2a1c1d3459f87c611cc18d80550b3e293a155c4f50a12143c15588a1149e052c09b83e302f21d12155ca5714a20a5c456864f0b220f14336883111ca0aac39485d88557295c05189e30c9e16441e2866d106213d4287849d055a0ac41468a55007e0c541b7836b027a23cc52b8a510b221e1433688310aca159c155823f149d0aae53282ab050e29443d282a3149d23ce460858091cb29340bc8043094a03c41468637027619ba450c165149d18d638988a08147049c2b2856709ea1424287850d13a2272c47b88e513da04f42c080a314ae294447289ed027a16044f287850f661e94527863514ae20c4246867907c618841ea815d11e6296231ac2a30601028e5268179093e09a41f184230062028c31a48f789ea04f4074463581ea0a32151c23f048a0f1447783d505461274532863506d6238a479c99d0ae5239652a83c3011e0ea2456c297115923660c4816f11b22942462ca590d522bac35348ad82de236a026c04d01f922860b28a4e82cf0d7418b412791ce049c175812714ae22b452a85650ace13d428788c500f223cc1e288ef14922284460858111ca059c07b8129051a0dbc532823f149d23964728a4e91e7049c1804091812229222cbca4d094a165a473ca4d02f2292402184a50ea9239624e88e38eda00fc31a48c591ca295c09385090a1e04f41f188c108e622b452a85650ace13d41e288ef149216044718167149e231411f828d007e0c54094836f14c92396093830091b31e4c3be869491af1c4c4f689e2918b293c27a850f02ca29223a2c8c11499188642d8a4e8b2f010c0cc412b85c6165a093c4f514ae294430f82970c3a0a2c09384070255173615980e882cb04d4120858082571adc159813d01d1049e0958a57115a15942b384f50a1213fc287849d14b2294430c8a490c42) (ReplayFast.packedGroup 6 0x18b41a543339cb2393c4cc8e5f06651f8e04b828c8fa71f8c3e9479b9b4a1e6c6d345b7902a22aa1c2c385013622a20ffc2db051e16dc0ff43339cee0cca4adc95b0d5528fe4ff8a6692bb296432d895d0ae528f6528868d0d29201e0f286948d47256c35146f98bf6201a378c5ab0e55052e11f823a8267052c09943fb8de21be4147413982720fea51dc7c70aa2197212eccd504ba335a51cc299051d28b64b78638942700d451646cd8d9a1442375c871051d0cce2fd86f30dd6134c27c83329333396472f8998941f1bac27c49db8a4e14b4532491b8a8a107241aca0f13b6246a367ca0f13b620d2288cdbb0d9d0bc650789db0a220bc22f4c9db141e17a238acdbb0e29144e6dd85128657276c195433b93b6283c19d46cd93b6283c36645a593b6283c2d245d393b6283c2e945e79b76283c4ed85110bcd181e4ed86068bdf276c50785ee90cf276c50788668a7f276c507853e859b276c1664563941e158a37dca0f0df5002e507800b194e32f2269ca1309a513e650984f8946f36ec6e14a35941e3292519ca0f194128c66dd8dc4945f151429a8638945b011c339452394b6148c555851a945707943284a2982760f8a513c1450a6a1072512c14b07c50d1e5078dbb13b60cec3678a15068d201e50986f3100d288e2b08cbe8ab727242ad46c38d860cba510ca4d0086293409d84af0331082e09e820a8c5f292c483862e943f044c057828c943b01d402c80f6829b0534099c13307c5286e25783109433250452d4a159b1e1cda509ca1314b23af450b8ebe94273af42aa8ebe84c3333c312425384a6293a12ec26104ba0a323aec13b0eb9283e64b81e519311dc65278cc1199a1dc20f2c1e5149d273652d89cd0a3128362128a990841282e020812a940f21747314a05904620a41454a038d720c4a31ac3c30c6918f634c863c918b0f0c4624a01856203a23bfc17b0efd27f6363831e93f317844fbc28d007e0a7a4f8c2b10a6610924f7c2b10635231601f831c84af1b4c1a54225844a095c462424f99aa093c66b49eb9492022c1e1885284b30fb429a87ce844f089c12c88c4867f276c5258be9021e0cfa4f4c6ad0515277e09e813093bb162c11d4335866a276e5e080bb178508ae65a8cc91349088e111822b118927664318d9c89af14cc1f684d71556148a3e7c49f0f9d2736564851e93931c3c388828a938f1a84321457389da2c1c2b949c5855a0c3c54c842493870a3415784369373292408489b8938329443898650937f36942e58da6937b0cbc66f8cf48dc736943718da6937704ec20e406f874a01bc1d646b582b21ad2197c511065d0c7e288831e866f144419b47038a221c0a167c511059d0cee288833a8d9b144436643478a220d1a3e1ca49110e1f0a2caca5513da1652297c3ef093a125215ac52f056926e6524803d0e8d26de52886930c1126d648080bc886310c452d49b38286113c211415f82c2057c211420b8a82082a4d6c3c50cf124be2dc892e93530f642a886aa8ddf196c37786de8e0b32043828c82934f369443b8da6934b158466f45318a620ad22dec8290b7a21524ceca5711de204c2c149999ce6392439e42219cd639b44ae82208f331e443cc8a668db716e437486da8f170f14477878a9223295c0c3816f0c3e236a002c005051d01ae0358910932729642ef84bf014a1112484c0cb019a0c4a450c0e9093a200605584248c5717cc31546e7811224222efc80114b101ce03982368ae3041c04480d0848b29640ad88a0818f091411f8a648167000406380c101660dd452a8a5114ae145c527882705ea29242ef846d11de23ac47883c50a0613dc40587450c3a187c525892d13561dcc4c0878b096229341898055130a16bc20e8021012e15c446b86490f261b9c25545718bc2163413782b90ae11b9e37381949323025c48a497f94ae20bc4bf4983949e09040a982348f1f1e3c3d2865e8e33260c4cc89808e2f1c5c38c828a931f2924083891092e725cc52c498d94ae209c236497f94ae185c419497b94ae209c17a4973899a10d2288cd0304de340216bc51105ae25c463b42d785ae323a4b8cc8119062a9463742219cd6088473643fb83be0fec42d496b954e08224b4c49d054e0c4a21aca590aa210d23cfca5b06c21e7a029c17b00a5185652483c30086183a165c091059511be2378a5a8c23184430a828a92270a342c5808d04d701ac1358913016925864bf8af312e9257e6f68e631c0224dc42e495798ba189c5268c8b191a071c63785f692ab2954181867c92a71f5435649518c5a37f225dc9ab0975253e1e8828f0fd622c2419ca57120219b237ec6fd199a33023dec6110c2a0b22392c0bb0d2917fe2d488328baf17fc52c43418bae1c92197c32f06810c361868c8e8a230b5c64843498a2237e4707434386861ef41a48d8c929b0d0c6c448638686361a288c51110c50d667098358832b1ae40ca45558aaa293a137c26f1491226644c8a56929706a4495859d05661ab23b7c0210edd227652481090122036217ec2fd14b1223652a85410eb121ce2a8888c813b027444e485990e6295a405c80b14ad20265278a090f8e21623f3c2691011014e05c805287d30fa43f345df8d3229422e7c49d095e12c4526868d0b9d156e2ad8a508bb71c442ef85da8d631ac4528475385d21d4a301ca590aa2)))) (q (q (ReplayFast.packedGroup 6 0x254c144817d03ce05220a8c151088126460a888968aeb15d42e0497f8ff202c445482890136254e0f4807c91a3292417d8353150d1a7604480da84d70224135418184ca06022f0c3c50bc210444fb41db8d3a076c46848a584de034a341c8a90aba22f43414857949e15443f2c15b04611f7e527855110ad1f5e3c989c90d2914c60f18a4e894332cc3f28a6a83131284298418183920a42066c3ed0312033405d818086bf050c2c080af084506061718a490302292c2638a4f04f60d7c322ca4b04f6015c3a982e3098e0ab42978399013224522ffca4b020e2642066ca49031206045258a6105c6131c52781e3019a18a42818aa90a5d033615684c70302292c17188a506be03340c08a4b14c20b8c26380b70a5d0d7e52781e314c2090421680990a5d0336525805714ae0e6414682d3007e0d7c1e2881081970994171810d0732033406581430bfe1184211449b94b2054422780e08823090456f43dd8cae19120c4c1811496143c27f850d149e18a40438a4914962aa40c442a387320b420c4c2a714c20a220c0c68d031213dc28185170a1a295c30c82e3098e293c0c0818909ee140c28b82a28303180c24d89011492295c2c880f5098e10443a7818109290a8e3eb8a4883030f14527875f0b0e06041ee418994ae0acc34682a309fe13d42878a4f14921f5c4b987f9031225fc267860885470b8c26382a28faf1a3415686b1949e295c30c8a891066290c4bf8953105a133c1e2875f0b0e0f762c789f88547295c30c868d0a6a2acc24a817f0a5e1ac40f48a4f0fae1f7c2a787c714b220cc521890112a6247c524896d0e9e14c404183dd13c6161c4f282a3042514be153852f15c305f41444adf8286160256dc7130f262b5256cc659162a18e24a4ca4b020e252256ac69515c6197a569ccdf066d2b462008974959f29245eb833e959736cc38a46238c4635ea3fec1ab0b090cf613487fc864f0cf41934ac987321472486c1e50e26146235ac1eb0d691e8648687a08c57330419746118f621a4c3c086110c552b166fe8358958725346ce46b383da1aca15ac27105691f063c087c0827305e409c4abf83d6067255ec0bb0c32263c52546ab8cb61aaa55dc2cd0bed2ade6d98a34956b37843694aaf94ae23f44ce4a8f995632cc35d8a8e955b37bc7004aa19956174c4fe8a2310cd0eee0f683ba87a704941e94a31812e1a9a4a9ca57120218642c8487190e2295a0eac1d505212066063836b06c91f2e01080970b190eee527827b07751c1e1f38a628597004c00a82ca8e0720644a94189831206843e5464792461c3c32343438e060d0a167c2cf0685134e1678706867b134c19e471594621c5252fca311bb528d65188dd8861b0c3451a42d785ae28d219bccfb066d28ce6468a32923b14f448e4a459542296a4fac9f514ad252e5228a50924b268452f45b18b62295a26bc4d714b523364668a488edf06844a5475d803e1dba33fc3f50eb900ce05c80328ae715cc52c41958cfe249204fc1470329027604f809c858b1fe4162422b8456293a50fc077143d1b1e01e8109038a012c038431f8d8e0c7a22fc45f08c20e62529ca4b10f6294c532404d9496042402646ef8f4a1bba554c0830d652a9e7008de11bd90ade15b868882eb09bc34a4081812602020b9c17502e60a22433c867063d29d653a8e6a954b209c4ba41fb949e078c0fd8238933328444cc422b998208aa1b2c3650b1517a66f08de8865f17a41974aa18a660d842914a9d91fa1ed2434c8690b72218254bca5b0a66148c54b841c9537158c35d4a9991fa16f2209c1b308251b1e2d285610d8d2a5e09d8360952b295c53cc8ef103a19ea337c19f14f219ba4abc957146528de6d88a368b4f169c32f4a938572197a548ca5b059224f247dc7ad11f5269e20083e71279269630e894491f7276c29e45d186ba180229ec425152a107a233ca5711d623ec33d44659cd639b429e846708ca17423aec1730eb9224e4d28a4e88431194212441b88422b2420d46eb9b4a369c4d386ea8e6f28dc39b889282472ffc0918bfc951f293c2b08cde951702ec22b4a8994ae23bc40e8678823b047440b4a8790f62042541ccf9066d2a066458a3294ff01941ae4a7d9b5e28da1b2c365018d29ee0f381e9051120c64188a5694ef2a9c1194a7590ee39b2539c20d1526083a371c563196918ee2b186be8be317c427cc63b09f1144636486e30a2129c66c28d9894df36bc51b8dd487f7320464181d705320fea536cde911ed29ae67a832e8ceb158c65a8cc88103020433a42158b16085238bca5b0e2e10c2534c535028a12bc1f9841c8bdf17bc18f4a63895e289a43bc46508ce0a32438c74512f51ee61e285b08f4f21dc3d341f790e21ee20fac1f503ee1072530c05101721d4a52fc91f14bb1a342db4a5384f20b4a323c6470cae271a3aec1eb0eb9291e0008744806700e401949f592de236433c45b191fa209c2c1453184da0f2429844dd8b62137406f49f38cc21a1a3fac5350fe917ce4fa89f314cd176e2f985da948b1ec43058afb0afd290e48f8a0911ad1f5636485108bdb1f5446f441383560f442f684129483292430082d1020a0e62353c6a7149524f652d89ed1279094e66a825319ad109e330842692b729643f5895a93331ecc3324007800e1eda455ca510d1a1c4c34a45e78bce) (q (ReplayFast.packedGroup 6 0x6240e4826f150a24242bf8a4f0572162c208835d012a240403e82bf08161a0c04d83d90b19072629a81e505f2293a07dca4901f61e4c0e480bb147907263468203039203ec3c9834d07da004c2638aaf093a180424a834f06aa13cc32f82b90829080e29a834d14962abc009849d0c020d3c2dd80fb0f26197c15c83ed114203a4212839906ba245403182031481072607d8793039202ec51e41c9955e004c24e860106aa0d3c26383ed0d1a0a0407d8793069a07245578013093a18041a783ed0d1a0a0407d8793069a292c02b865f05720b4c1a88355069e292c1f683cf06421a2403e840d1142149c2968a870132293a169c2d3073214d445041c9892a159c32f82b9082a02b61a88a4b00ae276c230835d015a07241f8841a88c317fc52744159496015c26380a7051a17fc527440f814a028420d440d94960e6414680931229029e056841f014e0fc605081be879b200420e410b821604341cc8143083a107c230849681f70d3452583ed0026131c29a83f101f61034557849d11421a3424a860106ba041c03280bb0799103607d83f10a6a0d3452583ed0026131c206890f1461103624e88a1092a180427d850b06ba18a207dc3f1069a292c29a805707da004c2638aaf05021274450818914c212543fa86010ace0d741a880810d120c8407d408181020a22056c0ad014a06fa205c689057e103c45483d90872078c52743b5876a0eba1f8c535069a292c1f680130b760fc4557849d11422834300810506ba0e641e680bb12f50fc61f8890f14610fc6009849d0c020ca21e6ca4b131e09bc183408194f60244040434d94ae18641a6879314790d3652b8619149e004c29a853102a20be43468586860f292c02b8a9305a50bee05c867285f3104424e860106aa0d3c070427d949209f4353415f82be295a160ca4b149e09ec05d87451492000414086010bfe01f41a8835d0132053c1188549150d0a4652d86390cba079440441118a261c6a07dca4f149609ec0f18629012e152407d811114c90a0624c83530c0106262b281888303293c13d81e306a60d541a7835d0b16163c2a4854f105621ec0c0427d921e02f213cc539011e0f0c1b083ae834b05dc3ad81be8297014c1444095949e078c04a85dd0a9e1524532827d04ca052c08b81a5052109d63cc86ae849322e4124426b905616a418d420994b61c4c21841cb94b61c4c071c9ed15b103862c5826b0519013e50485c680271a345248a4f0026296c0708a0903d20ab415380e308020fc4205840d0cba171c0f284110b02162c02781cb14962984048839904120a22071c01301c2293c15382ad01c6277c13a801301c2295c30c8901023d09d6525805704f629840488289013214ec08483990b1610b2104c0990a75072e3fb8a090aba21fc52b8619122d047e52d874f0b89038e0f285c481c329641f284c7149e038c0708a4b14c209ec02b8a5902b60a9c2da89df01220a2404c853b0732090411d40e18026295c30c8901017a09d455982ad14b20f9452b80130c3224042c883c5017a047c527815b01c229641f2815b098e151443f89b313ee022412182090396225c2aa82c081c3038452c8a5b12de28ea070c49b01c227dc20a80890486082213aca5b0e2627b45164209883209d410481e50b0d09d620c844f082a160412189f6829709d40a5411f94ae23f454a41198232047c1464249916a0f442d9857483d3296c389894081c703d407181ca818f29940638265041d072e52c815b088106c615c8914834f26144c04171849220aa0afca0505e9054652b89010c32193a0a4ca591cb613843ed40cd8d221d042ac40cb9202186456a80bd0e1e251203ec17f15c1004e17183ed10b2292c52482a714c229ec009809113be293a009c85914960a9c5248a6114f60fb4156853500ae03340b8807d054e21645258a4914c229ec26383ed1566032c52b85650ace015c27d83d90292004c04081a706ba05440a1815e834f0d3447e897e82e310e40b8805f13f105c61538a4b1492298453d83ed0512277c527415185f223420a4c2a7149629245308a7b07da0a244ef8a4e80fb0a9c42c8a4b1492298453d83ed00fa02444ef8a4e80fb0fb406688591496032c03e8535054e29245308a7b08720ab402b8a4f13f2277c02f828880fb0a9c52485650ace0fb427e84fb07b201f404889df149d01f652b83ed00fa277c527407d87da0a9c52482ad14c2052409383cd121e131c144897f0106020403e82d10136099445487f7109e296437a87ad02a227da0b1c2f905f62042093c30706162042065c4c707da2acc24a817f0a5e033429a81e90a36017c0308521055a21645258057149206240b18a490312131c1f68ab3092a033429a817f0a5e07a428d8a570a420f6402f806100ba0ab442c8a4b121e0f3c51880cb14960f341e780570a8e2a1c1a984df034e072c56440cb82e20f14093853507da28c45248189055a2acc17d88110196183a093ca4b149e09ec3228127085905c652c84c71566243c52b849502fe14bc14a858313ea25b44a287f70cc21a7a0b1c6a702020a0413c81b1034e04341cc814302c6294c415845b09d1058e0b0816302e128c652b88ef14612a1e525887b14ca09e448a4a31903a160a4fcca4b149e177429d81090b152796527827b10ad254e525832114620d720a4c0e50732) (ReplayFast.packedGroup 6 0x1634034829c81eb0a9428684f514920f0c3ac40d794a200b45268681054a005c000801514ae197c34a861f0c3a1f0435e86af0cd6027c2538ad707860f2c189405b8856035a016cacd093e289c01682b114a900b616e84f50a1e14bc16e8259159a127c51380f5081a13d42878a4906be022414680830efe103400c80870a622b3424f8a2714ae0acc1748a49006a051424f8a5104d20a440d1805b005a1a041b745318512020c524452f815a29221b7c2fb0e96292c41089d10c110d9e120824310320d9c1b7828c8a37129400c801b1415142e0ad827b047913f62e188548933187c30e8415880e1adc145437b8116214a16eca5711fa2944389849914ae23f452882dd034a292402184a50e2624441bd82b3081a13d4566841514ae23f452882dd034a0f1452480430e2613f43a4840d09fe143c05d8a8d012209cc06880870b2e01b403c8234882b10541e28a49008612942858810882b296415682b114aa27b422e82950c3a1dfc20a44999496182405185bf0c210b7625284fd14ae2924528891106f60acc38984f5159a06440d489b70d26292c545865f04de126452c851b078a2ac452a85950a160b7228dca590e261a4c5458a49094a142c2d344fd8572294457a87b1149613f45248911081a14bc0c885310a36296450487f71362101c2a5453194ae29240218a510f62292c0488811078a16c2297ca571492010c2068a510f62292c15c8af509fa024447e81a5078a20445668a5109ea0dec3d88a4b094a292427f850f055a0e640a08423014a02bc406449b8956126a28dc4a506f613d4566850b8af60ab41cc44fd949e292452b88fd14a21c4c27f850f052e021c0d28107012e0f1411b823100da01e442987970e4910ae1df87ac882b2944389865104de23044f68a21082a02441cc82dd08561f0a0a5c2ed029513a624f89ba86f72b3424f8a2685970dec16544e380de16ba24dc5e513c51266389828b080e117439d840a84a31d74125825114c9125e01e860e881b0a9c20644618f4a1ecc1ed441594a21c4c32888c104de221a206cacd14c5102e33087c087e305142cd4095812a296a1ecc591110622c21d7c26f0f2618545264385962625da1b2ca7914ad0d3647e88270fee215219ec26f03ca1a5219dc2b1075d08ae19a85f518ee2a04115432f949a1a0432643219982219a183c66f14990be604180ac85a7292c5f4810f0c0d0b061f285990f9d09d6526868109c609d20ebc1d70c96293215fca5b1412198a0e9c1d30b810a4619e8a4c806f293413480368477272c4e78556839732ac5278cc10ac20cea0e4ca49011e09a430a41a5860219ec411874483032f5c5248a4b17d2043c550415183c6293a0a7c3350bea31dc54085f70ac62a3c65585d3065e288c36140cb8efe129424a401385c6004a04ac5510871004e04a80cb0026100449e4013812a032c0e5809514b6032c3c980131155047e2cc82bb0889004e52480bb14b2025452d80cb0e261e4c00984c7023e02ec52c80cb0f26025452d84c7149e056c0f487c709d6126c21d88970ff2053c04a8a5b01961ef449e414f9496015c13d83990bfe03f429d8599034a243c04d8003115e0f444c5868105a9047e24e868d0c020d3c08f861914ad047e5258a190aaa126c1cc8307064213aa065c0cb14ae209c17a40fb8286113c20f40cb8196292c04a8a5b14ae004c05d861d0c3e292407d840107ca2b1c52c8a4f04f617fc0278a0903ca133c32e87f30a8a1c0c20885d081f7295c524861f0c3a02ec0658a4b012a296c009849d149e09ec2ff8aaf0c020d541a7835d0b16050c48d8291080e29642cc8a0c81971a3452b8619012a240406583e5023e2962065ca570c320254480811f012a004c52c8a5702a212745248601069e0d54527858b0c32296c48085910c1a00e441984c701961d7c393872911b5032e06587f9057a16d44048384819713ac0518911109e1574267887f0cb1030e20880e0815b0514465404f94b6101c0274095812a2922053c7270ad902561f68013098e02540618a4f155e0a0424e8601092a159c4bd8a4b04f6015c05d85ff06ba02b405340c5827a1602061c0fb14ae030c3c987110d1a032a061ca570c32030c04a80fb03ca0fb400984c70a6a293c2088151093a180453f8494818703ec06187930e22295c34680ca8187025407d81e507da004c263853514ae18640a88281039212740c4826f04ca1a3430084950afe0d541a78567149e0ae41b2882b0fbe152452c86b10871025607d80c30e1e1c440af8181149603ec0618a4f04f61c3c04a8aaf00261274300834f06aa295c0f280bb0e8a17fc000828d00fa053c02f82410475030e0c08a4b00262abc24e860101f6079429a8a4f04f60be4208835d0bfe030c062831283032abc009849d14ae05dc2dd80fb0c32240433685910c1a1ae40c0870f0e2225120c0c49d0c020d3c1aa81e50a6a293c2f0858b04de07344b38668812b2abc009849d14ae03ec0f283ed03022abc00980fb0b76295c04a87110f26032a0c0c1810e1e0afc296820305821c44387815e857f060452787110e1e1c4c24e81e507da10e428d854f0aca0b040af4203949e159c2a7890c8303292c02b849d0c0205f40bf81e507da14d40c48a4f030209ec208808112a61a2204ac619093a18041a7835506a20a040f283ed0a6a))) (q (ReplayFast.packedGroup 6 0x1a6c52840879246268c2a54035917e230c533402d805a29345288a57006a292c30c80a3101620a426787b10f0901ae3168dcc80b7296408f828c808f293c2c5828d0b02028411a403592f629440168a4d013a1a0452b80351362011c02d877b05b61b6c035405b94ae294430e802d149a1a0401a805b010e281424c80470c3e1174445846c810f1c9c1d8405b808e027401a89b114a2295c30f861d080e00b4526868109ea051c02d872707ba1984497806b91fa1fdc50483d11161016e2e68498808f294452b861f0c3a00d420382dd14a900d60238a5514920f0c0478a4f00b6021c52a8a591492143427a84ff0a1e2b341d282a9006a054c11a80af088611a4054405b94aa294452480bb005a2934340850d09ea13fc287810701161d0c1d4826f00ee01a411b81a3039a016c15c89d70cbd011e52c8a57005a293427f850f11fa011c00c802100d6083c2c58a4e80d70a640108019017629440168a4d013a1a0427a84ff0a1e01ac1378a4f012e162c11a884302ba197c16f89d50dd21b9428a404794ae29245578acd09ea143452c810b010e143c27f812f093a02a40be81bb14a2295c5248acd09ea296424e850f09fe00b4526809d0c3202a40be8109149e23f405d80390292011c07e8195102106ee01f828912d20f144c641958dca295c30c80bb0d020f1437a81a50e4e194c0ca82df13a60ae4206884b109a1b720bec28d055a10da0a4ce5b14b213847248e090c5a33ac0168c5b05b20b5c526809d0c9631bc63b8a811972294452b8a49021e2f5c30c8be90d9e32d46678625150603ac4a68aaf1af6360c2ea800b0dfa0d0c6cf87090e2a042c01c88b31b9628d438e85ab0e56143c27a8a4f19820c7c2fc861d0c3e1a040a480f30f4a1ecc16488271356235c233817d1301052652c84e11c9233045278e5b021e32ac0e584110ac228dc29b83471baa37bc36c8e011bfa24dc40f885d1c9a398c3ee81490bf6136c19384f90bd61cf424885e70066363a0bec9fb0f6d02a6527844f02a6108c0548234825f29245548a4e8217295c418846d078a0b9c1748471149202ec2868acd0216041c040881105e61fd2085ca490a1a143c04383cb1552293a079ca510e261d22077ca49007e042406a40eb845629aa058c2c9131612ea04eca51013a29545668a490a1a13d427f850f14ae15942b380b105ce035c24e82a70286109434487f901de042c4bd80bb0c32293c314827b051a012c07e890f133a103430080f3025e2062058ca4914c202c206bc2a701d102c65668a490a1a143c0758a4f15521daa04ec50d09ea294452b85650ace2b3416e809d0c3e02ec30e8407149229641e1808f01ea233c158849d067610944e1807507661d0c13287ac813b2924047817d0376021c52483c314c20b744e9850d09ea295c566809d052a0a241e582a50d120e943fc88fd07b102760dd8087013a29241e182dd09ea2b3405881bb14920f0c16e89d313ae00b452684f50a1e294452b868b0bb21a5413788810c1e00fc06b828c8163101c52c80f5093a02c44e182e7007e22720ddca49011613fc287817d00ee01a42ee417d8786143427a833a81631274470409d813a143c52482ca813b02c409e817d0a1e2b341f1809c816302c40478a48816314c45288a490a1a13d427f850f14ae15942b38acd1026202c0dd80b113a623f448882f70aee02ec2038a5908560a240288a4f04f6091430187df0ff202bc0de40b1805a293452881bb0a62143427a84ff0a1e2b34527827b14ae204c52484c905ee0f0c2fe83a5056602c447e881313621fdc504849910d2168c39381950ad502c652c82450c061f7c42b80b1015e019c01a41bd866210320ddc4ff0a1e295c26081bb037a2964118809b09ab23f426a453194ae267447e452f94b20a342cc89908857295415483c307491036310851c86df295c40988fd09921fb43d186ac86bf37fc40f42dd80b613d40a38a0084f3295c502880a80b7016c27a8a0081e7293c13d8808806b1acc1d483a5051203cc1468035113909661e28300847f09ec2ff420f8f12068e52887130e920ae411b40f585622282076ca130519035e27f8a57159a044c07683b70af2168a02dca4900b6143404784f507860ac41d2405b80b6035a075ca4f0a1a13fc2878aa90512021c03c82430469035e52880f51222133a02dc0f5005a293406b878514a2068c06b865104de292428680eb00b602143598a4e80b7016c14486f7014d068e3d88a4a81eb1fb452b88230d5a223c23640eb805a293406b850f14a2021c04586810d2a1e4c10540d7805a29345288a570c3218743a2877d0c86057414b8a4b1492016c28684ff0a1e035c5548a4e81af0a2406b826f03f2203432f40d79492023c52580a794920f0c01c860e80b7035c0168a4d01ea0a9400084f50a1e29442b28567014e035c0168a4d000213d427f850f14a2295c2b28567159a187c05d86190c3a1d142678a4b0efa197c13787930dee083c4408001099e1df4152864302ba29242058a4f14b208fc075833100b5029e17387850e261ca4053877d149e15fc24e826f0dee083c52483670c0103ae21284690885035e566850f09fe13d4286802d01ea292415c8a4d054a005c0088a5701d62944524877b0eee035a075c2e706021a241e288ef111200fc24e831b01d62304527841104f2) (q (ReplayFast.packedGroup 6 0x1fdc2298a09017606440d487271252295c30c88fd0d3e087452b8727030e064422e85a311fa0a5c413846d078a21fc1e5823a843b26c43c0840b0cc20bfc0a387e908a208742428423125e225211dc727030e064422e8a4b12521a7c14b87f7047626840f7805707ba295405982a90dee0e921eec753051107be0e881ee84771c9c350865712520fb401683dd0c86293410e849f0ad608ea16dc9b10db60b6c147476b923e197452b476987ea1fd234fc5450d3d18d6158863488a7295c47e876914aa282414a861f104e160c2d1876b10fa11743938498879f0f3c26284528ed7168c43f85828ed31da4525861914ad1da60ca8a4e85f300540068a7b05f102be05785808ecf1b644a845bb8efe05642dd47618efe16ea3afc3bd074517ae4b785ea8eb3011402186688e171c2c52d4737949202441cc808b126916266e686d90b1107460e888548863296c164843080b31cdc53e402f805e016407e475794b614d41f381e30129149629c84c3005a0fdc29246c994fa28dc50a86c889670f2413884b289970f3c265845283a7074c52a42df94aa0f0c16f474394b20af44b94741802a0a9c534413f84d204fa392c5551412141238bc2b1093a0f941e6843706ba2312123c247149d1c2e1fb82b686cf0ab414641d38786074a109c36704251c26637864b0d11147e3b88a828987147c5668438897b026c26143258eca0c9225ac4b5097a2992381c0190042244a280c4010aaa140429843d98fe627a2179c3d905e516f63fb89b10b7900d601a8df48b3f1fdc2cf42bb895e1a34526406d94b20aec226806c8df3295c37a88528d9f14d41f385208d871c243858a151b391ae62df89b10d261e04359c9070fde281442a45f7866a17da358c89314d51a2663b8a808ca725142b486528bcf0b9c34445879146294210fc2e90c6903c60108023003a14cc2c340d581aa03c42f3421b843e086c0df469f9412278a348c9c50b151a0e52b874505ed19ce4d5882712f11936171864c8cdf333467145fd8e0a17f22f7ccab0ac217ba2cac59514b507460e8885e856f296c2a8850485430a8415b41d394aa023c29c81d28cbb209c3b942bf94b61c9c15f425388020afc12946598b4a15843614067846208e4033875a885b09042164035806a37da329c699134625d2327c83b107219a2326c49d1009046e258849d12f9034608d808b01a119161e180430ead131e24e84c70929109e3878923084d18fe52d891f0a1d175e527815b0bad174652b8827059504de09b8a2488b304f442d445587ee1742198c33108aa116443d44218aaa28243b38a5a828314cc43b8421091205041464421855e108231ec1530885000e00189fc8c530afc52c425387ca2962001c253000518863108a508c4b20c440546218d3218221f8c2a707e115f62be83850c230084183460d817619b227ac4f5149900ee0bd82e90075121e2aa8a091399093e1f387ad084505be52c83e5090e01b2001c605149e000c127828c81bf05bc2b780de8bdb24842f645fd8dfe28e40eb45eb905a20bc38b45e783ba18fc3b6445f88be21ea2f2c28b0fda27a22f0ca49020e27aa2eec65500060bca2eac8fd06c9174e157844d1419174625282e310090e162be83848a8715542a145bb85120fbc514459b8552166a2dbc4a5008603c20e1c2af03860e8a2d7ca5b0a660f9c04a45a994b215441f388a68a0f209c283453793460b6a0e5c4b1093a072a27cc4f90a6d165e2cb818702de236a2d3ca770461165e30f8a508b2b28242878afd0cc5163e40f8589956a37fa06fc68b01bd161e1f383848af319b433d80bb078a0c1a1c2c28d0b320e122bac55508de293a2b6c27b00ae06fa1bdc49f0af90c1e524839906f60a32176c2e90ec10706526814103820c1a0f6c1eb03da0bb22b5c1770ff5158e3678835149915765248091131d03ee4d98ab301f515562aa8a1714b115664aa82b30625155e2b08a4e8a970b8c50144d581361352186c30d19020b5c16c8c5d18b62a8c641426b85c609aa124c249149902c640a80b08817061c205453f83c621b2115c53f045503ae29f80ea834b069452b423f847e292a1e3cadb14a10a061718280856b0f1c15a453d957e296a28cc9af1331141652d85050a31083e1078a508a63278452d419586ee0652177c1e11551014e177805285e70bcc6fa450f9286296a27fc01d0032075a27cc023003e075a27ac0430ea911ce13d889b0ed100c62118031033d11c62f2865888d31e3c52844458c7a2962220c145095e10fa215c49d00a9105e1ac8dfd1bfe18b46e686d283a7074c52a440d94a21a343eb43e38fae29421ecc29b0ca90ec656c8a5a875329443be87d6874f26ac2db42339ce23aa437c406d94b2111454f844080131ecc004406380da018c1194385855e14f2179cdf7120a1eba043c08714b100c601887e085bf2954158888c83a70a941d2411d8832050420b83a700de21e208bc817023a045c2cc41c5838a074a16ec4a508e5047e08f8a58847b01dc034823c8147247c051424d8732093443d42cb94ae186448380bc848b268446c8aa4841f15fc57d845683970e144bc41bd817616220ddc9dd149d068e49c8288832b0214359414991fa28243fb87c4825f12744f7411f857625ca085c08d14e502a634687cc81472684413896081432a043258956813b) (ReplayFast.packedGroup 6 0x293c24e820f0afe2924208826f01aa0f1418042578056009452488b31b96043c7558bd70ac235ec724817f02f629343258ceb18de316c65583470db2162470183591c120d0442e881f1c9a3994248873109ce3784199862d04ad141e23c8025005629544598a4889431db4528447988f2207436d447994a205ec526829301ce18742b487f0818714d4061446b8c622ada1e4c56109410dbe32586e319d6293c660832399920c4e2b089bc81cf12440738a5901920fb42738a4e850b32ac3a942838b12207a109c5b3064505be3e38a4e81cf293c0bd80c900520094015809d149a039c5268a51052623f40b788130aee02c20b7ca510f62296452582b90aa2078c2e480f9078a16c2073ca4901e6078c29a841101ce197c13786f714aa2abc24e80d5078a16c207cca49102219041cc40e79492078c29a841114a20a4c26789d70e9e292c07383c5104611b2073ca4910220e641d2836f0c810326528809d08f2296c064869502f62934524861d0cbe1e943d9802500560a4c0738a51013a11e452d80c90d2a05ec526861d052602c2073c8b314aa0b2428388270b8e18e44c2828508ce0a0c53340e585620c72064c29314b62944267809d00560094013802908f21c4c2358a4f0c12208c24e87270e5207945258a490e46042408380c90212127452782930dea039c0728641062616340dd82b3153e1a72064c16f124e1adc26a82b301f20c4c300890904fe03241e4821282df29642cc83350ede1fe40b7469d882a2962304ca5114b605ec52682930e5202c21d2ca59097e0e9223cca5108f21de452d87270e52057a23cca490f2200a4012826f013a1824525869d0e8e04242a086290b8a11e452c46f78dee292223cc4790fb51bde37b83c311491a7652481070d391e460bd8a4d013a295452d8a510f22209c00487b7125624b434147b7904e198c31c85070506119c3db462988020f9431447db9366270a3ebca510c32252a1d8c04707610d364d0834c8f9f008400f801904de1e4c0708a488f9b240c0eb46439b06190a3e3ca491496043c5eb8be919d629343258c5b063e3302039c2b900e62452332c99f14221992197ca4d0f260cba3e1c00f0eca04c23e0cd850bf1014602887648ecf127c51345898ece16223deca4f0fc606ea3cbcacb0f2e19ba3bac2070e12317221fc2890eea04f421f410b8486042a3d7ca4904d2010c25780d48d6731bc35947a38bfa18ea3cccab70d3e1e5e50a8d988207372c4488dcc80af292c04c8057073202dc081478f94ae1864419478985120fbc2744785893a0c5a22ec34f08b90c5e1a782ad062d07fe3d8868103fd1d3e52886991202182430c874e8f03051c2998a008ee70b243b9469184861664348433587ca2832103c335150228cc4b885f6840b081410380d28e0f0ab4383477d91fa07ba3b6c04713811dae2a4854f10551d4e54d89bd0c561d062b086ce8e2f2a0440782cc8bbf18ec40785ec87f30fe415e85de8e2b293c3b289e48e07287c11a470194b607b42d7424b86c2149211bc2770496025c11b469794a21a5c4a545258aa2078c29246db94ae23f433646cf997e18ea20fc4231566107a361c9f1079a21e235fca4f198215846648ad28d77209c3ff42cd859a2a04519897115751ace24a8c7714661c2462e8aba8d431794371864b18b9134e37d84d282cf0fb40b345798af2295a2ebc5d714b10cae24a832a8d3f36d451a46939b6a297a337cdb50e2919a64a686c28cb325346cf465790c61b0a321c8631b3d0cde67083368c573384535430d861a32da313c30d1971002e186800a85af0b5c65b460b85ae32e22fac2d70015158e2b186ba8bdb158c35f45e58ac632d219ac3350c4d175619a85f4859b0b3431345cd85c61c5a115c22b0cb10c961928a5a835306a4359456b940a17922adc55b14a114fe115862a881706a4205418d831a294217fc92105fd14c600f87028a3f1b3c52d442d885a293a22cc1df08b1061e2ea8a5681bf061c06f450387ce14fa0c5c18b14a1130e2618a5a898f00443a04451903617b21eec849108e19a2050cbd701420cd41ee89570f261a042358a5687bb0cd42fa82d719d61142050cceb066a17d416b83dd0142114622884c689a71bf426944c7859e131c54144d38a3e0b3a263ccb90ee112e6219892b0e8912665278cc10ac21c0224ac2cd0be9114e67584d308a60b5c19a85f4890b293c66085610cdd1176156860088a73304527800b0ac21c02228c00b19721bf21eeca4b17d2043c19540dd873203721d2ca5907ca01b21bfc5450a6a14c20c6c6930c15062e3c988aa81b706340c580da86132b1c31a83ee860b12e4533899b10bd011e0238a4885ff209446f4167893a22840b342a9893e1dfc24a425b8b36052a11dc61d0e8a251446f421d83c610420e1c2e300fa131a023ca09043a295c47e85a3093206941e282a9017608ec52b8a090b46186410e849911fa06941e2887d14aa096c11481490c3a24443b580470e2611744f381c306fe234c46a8309124a0c12154c87d056622320e1c87d14aa14cc15983ed03860e8c1de80f514960a341cc88c6808f145c2818a571412168c10e849911fa069443e8a550a660f141598619149602ec047883d03860ef4154801b008d0aa61468399118d08ee5268a570ed6087424c8535028a173210ec76b07da))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec03b823480cf1fc403389210a0e1b4406f415594ae1e4c025865100cf23643f8402b9496014452a8a5b0a66295c47e8a4f04f6019c1ba83c3056229841b0876502aa00ac04581bf077a0e8a015c05114aa296c2998a5711fa019c1e18a4b149e0dd410d8a610eca0fb424e89f101ea0ac4015804b0fee238441883a90b960c6401f88770cda171c30f89a1091e15a439286a88437295452d80511496012c52b8a4f00ce204c0ca83750f26086c2e3846a80cf296c52a8a5711fa012c3fb805107da14cc03383c3093a0ac407a825700de138c3618831007e0c642e583a880cf295c40985c700ce012a10dc29304360a240a384048437204c47e87f70526187c34582890cf219fc32783a880cf204c3fb89a1153211aa015ca570096292c52d805107da29542998a4f032a09ec0ad8551047a0dd41e1807d005629843b2402b847e01f42a8815b04f6130447e87f70f26204c1d48583107220ec340847b0d8a00ac11c85c30b82086c0788066847f127415880f5037e07140be423d949e2954025879314ae16bc0f288fd0fee1a34268865e838b00fc23e8318837f2954045823d0745059e2d3832680971a3452c8a5b00a229542998a4f00960ff42e68a4b012e08fc05c87148097296402884c114b60fb4527815b0aa210ec52a8435149609ec2998a5711fa14741ba82c5058e0f5c15b805114b6292c52a8a4f032a14741ba807d14ae23f43c988130b06204c47e83c314b213041f68603089e10d43fc815b0aa210ec525827b131618340b3852f009613640e281be856f29843b282b70ace12741e18827091e183409788e107a625220e2c83b0389147652d8a4f14b2014452a83ed0b5e07943c984c1086a197c3fc8a5711fa134636886ba80a3295c0288619120219b4417882d13921e1a028ca570d1a0144188c82711fa09143364219807e0d54188405194961a3452a8a5b0a661e4c52c82df06ea293c0ad855104f60f0c15884d10116041c04b83a304321474028823c89a3295c268845f0e1e1c444a2860d11f9134652a82b10786296c5258533104e0f84084803f10210f8652c83e70b3210dc30184b109a1086605c871482cf022c14c801914960e6413d823f02ce0c1c06c85c3008a08641f0472f9bd206ac537432b859a203c195438b87160e1c4dd472d8e5e1c5c391c4e11cb11c1672687048e43363c38686230cad0d266fe83488e3f1cf4739471790ba1cb2382c85d1cc91bfe6f78e028dfb37b438f46fb9bda380a2fac5f50df9002e00586fc8def1bec37e46f39d521cca342cea9141d193675587328c533aac37945a79d56283a27ec0110e6d0f662ff84fc80e71ec4039428b87b20a2a120c70f048101be0378a54874f0fb431441a98d0a0e9a0d0c1a10351102e1f2864c8323064420542b58aca0ad21ffc3ff14a1158e2d38a4e846f08dc52743f987f2296222cc5e50ac50fae1f5845888b7116c35b45e5840e1792253c4a7091113f64a48167121e13f2375c5c914991b6e1348145042b022410a46658f2a261c33345a192161ecc332456d8106168210ac1e30a6a0852195c32b15010f8640a83e10ad91b56289871c8813170c2b643fd94b20ff43a140e5895e03921d4c4090daa217a06fc0df07511b3630c80bb0bfd0eee527815b07750ef61de8552814b1bfc052456d93561f220b9c1730ad9087e158821e8933002c24c4405880a1f0a25cc93d0972062a251c7a313f90ad625182b485970b2c4098a5688d71a344c5846a82e305c41ae40058dfe1c1400243ff8d321f5a0a6c3ff0299139634c84e48d2b14d434a817c8bc312bc2f083848d6f363c56186088d3f20c440a864488cf295c413846680b336146cc80588d3b14d407d46958a6a26ca123c6230d9906b666b824719a9008e0118021137d06ae0d581ad0dd506de0da81b70dd5190600c801b137d182655b862307e9001600281d68bf3079405d8a3c81a3034452445c980860f0c15886451572286a2e3ca570c3a1b6a2c6ca9b062516263648dd48aef31dc38b454f832a052a29bc71314b50c8e6608323149d0bf64858664840329643fb89a10d52080417e45078d1a083a27cc6e30d7d0a1e1438a3e89cf373455b447994fa1a4a235c9a10ad2260222fc0bb0d29069e34681a680df0ac4299806e88b72b0c23543f59b060fd207bca550562095c097842b00de03da191c6e30645108e3718a9a87eb19643cc43ad932e26144bc4359934222b2199c2b105da1e2215dc3f51375095e52a82b10a660eb2120c649081505fe05d8a3c82cf292c04b81070a3903e65268a490eaa1d8c14440e7949e00643e54037949a0a243bf8036814b17b44fe8d7b0faa13e41a3409d893a12c415d89768057293c13d87e48053166419a402787a212f2012c47914a2009c3d88a4b019200a4012802b149e078c29a849d07da292407c8811031209040a1842308b6117c052854f046900ae1e285b0804f032452781e30a6a11e401480250056027419980c907da11e429a8507149e33040f18a5101ce011c30c8a4b17d200ac0128a491166372c0bd817f18de05bc5268c5b05b21c24567836f1b0a35ec2fc80591baa33ac30587711506196434f8def00161bf41a186570f2e1c8412b87490e1e0a4c4e48029004e027424889a30a6e236441685210e46155408387f304761df415981668667) (q (ReplayFast.packedGroup 6 0x2574111828e89e316ac49b80de89db281c1eb83fd09d7169c19342c59982293c23c82c508e1080610081ee864311e41de846b0b563734395862d0641138e3e0858889b724dc05f44d18c5a0d62266ce710e461c7a06fca070e2e037a260cdcb00b237a437d8937017e125624a81b3038902fe382872d07ae02fc19344b994da01666c7805881bf0f4c1fe80de892b372c52a88f70ffa07166c781c4817f169c1fe80bf09c239641a2447d8272092a001c023036e000a239cde11bd111c623c8623069d0cee1428623067511ae23c8a6f077608cc0b344599b9a29ba222ce7108310eee6f083ba82cf16ac49b816686431efc1eb893706420c9a0fdccab03f5059e5038717080a0ff40b34321940e0ff42d342f18a7e0c846c282f0801f007c00784fc886b1acc24a8576885739dc31440bf9cee02fa20cce770bf5101673a862887fb39d405f43fb9c9a1cfa1f1cd850cb10f8673e85f087af39f432643d39cfa1bca1adce7d06b50ef656586fc877719bc37e43a98a261bf21b9cacb0e350d9e337871a86bf2b2c38e43598cde1c72130c5e504c10d563718260869f1b24349433b8d92375a142ca7d1bad07ee14281fa809f013c52d40678032019a188c31114ad071e14281c685e72144179423b91b208ea113c22713ed08c61188a5a867328242ba406d803201b203fc07f14ad015e4c48056850b0a14350433786861c82195ca8309a61c82163c2c7126d0c6e11b87ac863314e40f183e7012902966c780a48237167425d409d8d32046c04e86cb0d0e2512162c2c5063d0296052821a85e7156434742858656070a0e3c285038e08f2163c2f30f7d0b1601181b70bf90ade55b83f5004606dc1fd832284af1794664406b91ee01ac12b429f94aa0f6c2f9867c852714a42a484c284af1b642c742338bd21bfa108c1450a6a08441198a62848f221435642318e52198a03eccab149e33042b0807d13f9013e267804e800b175465582d718b6081c3b88cb3149a08c4569800512061162120c49d005108fe4ca81a6847b32ac62d8459137a155a118ccab153608c2119c367028618cc20f4227893a0b8c156834f063508961f3844480830d540204223844e088c52c87eb044a1a8a072c4f114b5010602080e4835b363c54189d90c1226f40d6423195a61d0419b405980b237520d7ce75035d07ee52781fb0b1a200c22c421b9b1e091c1a34031855e00c20fdc313149d071647b835f120a144436941b9940e06e20e1c5d50ee907060218918837f189c3b841b99cea393472f81af8e2e08ca0b9c355118905565258be9021e116208fca5b123e165206fc685064d02fe73e86e080ff185c3a6407d8c761f342ef405791e21e74333402b8ba2292c527827b00fa295c02b802b11fa209c3fb89a112f6061c2d8860d07b2236418185cf017e015c525802b14ae298403e897b11b223f4413860d149e09ec3fb89a107b201fc1f68013069a07442e180df0c8e1a1c1e8802702ba154c2b140df92f623642e785b113421fdc47e8a4b04f601fc438823b00020acc43e87650aa612f442b82310a7605743e884ed10ee283205fca4d02ee010c0e0829f153a172c3638367143501f60cb805714b213040158a57134e292c47e88270c1a25ec4ce85b10b8e187c1818a9114c2293c13d86030aa210d422783bb00fa1fe424e868d0f26000417382a7017e21c44b4829d0c921d644b183d880fb1d9403e82890bae04c420c81c480af17445258057020e295c01588fd104e183406f85b10606010c40840df94ae293434680df048a25ea06fca57149a292c015805714b2037c527809704f6056c2a8856281bf12e452d40bd8a660cea02bc02b00ae295c1048a5b125610cc3a2897a80af295c02b882706b225ec2e3861f0ca5015e0158a59134e02f452580df099a293c1fe85a9023e056c3ad805702e5037e05e8a4b149e00ac52b8a5911fa209c4d389ab01be06e40d787e681bf296430184350b321fe4363837310bd02f652b88fd149a295c06f80bd02aa187446c82411349055652b8a4d017a1a34417882d07c502f65268a5701be1a3405e824481ef14cc47040df81be295c0158a59134e293c4b985a9023e0a3447e88270672183402640df949a1a3452b882701be091417a40df97d2125462d82cd0c16292c087802b14ae2f5c2f28261104e363c73e862d1c92296472d84e1134e037c6e58e0912f62abc2e3861f1af602846f086bf0e422764289871b0b561cac07b87bf126e281c73a86e109b60c9c3b985a681ef2adc34e89be81bf295c52c8a4b104e23f43068a4d0d1a14cc1e182b1149e09ec0ad855107c207ec077407f94b61c4c2e2406d803e1842033c01f004215e2015c1970055012e2558470805700ac389804b0b8a011c0c540518b8e2444164404b94b2295402882b1078600ac3898a570f26019c1d384c1149e11cc02582e300da194421586cd0b9a150c297404b94ae23f452c8a4f00561c4c3c9806709820e9c23b804b00fe296426084350ff2134203fc66309d61fe426840678056295c0258a570cb901460158a571026171c48880b080971c4c2ec818b0c3a0b22015ca570056240430c88270cd900ae52d805107da29542998a4b005601fc0aa871114ae019c025407f878612741588a0101ea298417180f711c20ddc1ba83610116070c03c807f0746) (ReplayFast.packedGroup 6 0x18e452c804307fe10cc4958a4b0e8a034c4b48036829b02ec048829702bd00de09c82ef006d04b64f68a510e2614ec31c410d94b200b428140e386062632069c303060101b616f8a4d14a214ec46b89ab104e069c02b87130d0211a423384aa805f00bc2e4806d14a2038c4d180d314b61a6416f8a4d0f26141c02b8427100e28f410787110a661e943d9894515a210e42aa837881c7038c0698a5903ca16ba071c3ff1496038c0698a5b005e29641708a5107fe292c0ca83c30f261d2432882b90d9a0b92071c1c91499034e52882df14860b7c4f68a510e2600bc069802f01a229341ff81c91495034e31c853b0dd5034652c8a5107860ac407988c10a760ae430e86cd0b520f9c299809d043101b603683ff149501b601782e301a2010c16e835306a20b7c464839f072a0e74152806d0786294402983af01c6296c0ca82b50eca24ec1498567038221ec128827704ce0752068ca51149a1a043c980d114961ec430c857e81a3294416f806d149a1e4c0718a5b032a00bc171830914a20b7c0368a4d0f26038c52d81950d0200bc17180d103ca034c107810d010a12744598533053227c416184c3013e155436086bd12b60952086ca5101a2079452682df00da1e4c07185ae81a7294416f806d149a1e4c07180d103ca0a4c52d8203005e065417183c3010a0ac409784d70d9a0d442b2827704d503465288a4d005e0b7c036879301c6296c0ca82e30e92194415c86cd010b0f0c24e83ac80db2964036852514b501b601785c914a21c4c0178a4d118203cc15c86cd0ae900be528802f00da1a64275406d88621294528802f1362010c1e180d1010a296c21882df14a2065406984a5078602ec03683ad05620fb4299858c81a7034c1cf88c910620bd2069c3af0ca21c3c388815e81a3292c3d886190fae16fc2ed8697034218bc2ad869b0e22076c30d82730c4a03441634085886200bc16f8a510e2627b41d880e3010a0b7c52883af073e0bac46440858c42292a017c43100860f0c16f8a5114b200bc528808514961a643eb402f8cba1a641ff84010ce612c41588a1b005e294432e8827125624b4341402f94b61544277802f017625ea017c9f1089214cc1588a4b078616542be827104ce0dac017816911f5021652c808514b60fdc2a8843107860b7c52881950a7a034c0f2870f0e22025450283a1073a23241e5847f091a05640a6843b0732174c17a40d385be296452d81950a7a0fdc2a883c314a2034c17382e9079611fc246876502b2053404a843b07320e841d785d30ca1034e52d82df14b2065429e856707ee154415a8043078623242db82dd054a0e741ca839f0efe130c0f587650122284c0698853060e099c086833102a6110c09684b5049a10f22e9c0bb10a514f652d83f70a4614f41ce83cb1191021621884a507860b7c52883e506f6191404286251496176405d88cf0ba60c1a2ecca5113820b7c1d7839f05d62322218c43114a2293416f842712f616c4447823a81c7294438984a101c510c65288a4d14b2178452c875714a2293452c82df0e2623042ec861d0a4a10c22f0c65d0eae14ee528853b11810b962d485af06ba07ac3b282e510890756252812b02e207522efc16f09c5176e52886b90fad175e53885cf8c6229ba06fc9d914b2138472d87d901be06ac22c40df93b2373452c84e11cb6116c06f42c7910e18da06fc7d9075213c42d58641058e037a2dec04900b516ce19484af0629167647e8a56889f2964227863c85270a4c52d459980720c720eec1dd0c6d15d652c84bf05c60f9424e82b10b9a05cc2a285748b2b18544dc83a10bc1037e52c8e5b09c2037a2b1ca5907ca12fc52b88a700b6013448786f5152a089a278cab70ac5116623c83bb08b213c2042c2b1094a02141d0858d93760f2a283c61f0c3a236428344eb94ae09144bd407f94ae18643c689010bb61c3c03f889887e7295c3f888d915110f6e1a28405088a13aa10cc21902f90eb629988e10c6a0fca1bcc827075a0f6c2d142139316084c1bc452f94b2396c270858c89b737a472483a90dfe16ac26d43139982293c29783128b1f39246378a4d18b6192c18f84471af61302276ce090e1a116c1d487bf09d90de61bc8a548b1b382436a8aad09d90b3e1678e090cd204442d5872b07ae0c9c2d383fd140e24dc3df83f5088e35ea276c5ab09d916165258be9021e16922bbc3cb0c6d15d6439805a82cf372c1fa85750752059a2bacdcb07ea1f646e58a550f7e1bec3978584894f293434086550bba16cc37481430b82113c2534563877629bc2b1405b914e016a2b1c23309e115664dc857884af042408383848387070c637860704ad150e52b88fd102623bc33d453b8c3a187c164425784ae200c33a437991de0de2109c2131499000e537800309c514be3598c6f149a316c3258abb0ce9144e3168aac89f7165c20340e381c6296a15ec2bd029513361e882f28833169c266841887df0fbc3bf81368947363c56184fa836f008c0db8513094512566e580591bd21252005c30d001514a6313800a8a3b10d4313451988460c4c367862a8a27008c320825c88b31efc119862d08b10a1614282331bd2105a24acdcb0929144647f85188a0f27cc329441b8d4a256420d44fd91fa16f227dcd8f06ce0dcc31187d888e3363c538847089db1cac49b84ec8447))) (q (ReplayFast.packedGroup 6 0x154528800307da295c4bd809d084e08ec1598a62813b295c41380070b620f14525806d07da000c252804314b20274279848f0aca159c2bd85b7062a03541cc82670326093c092836d081203f204eca57104e294401589ab001e29547248e091b9635ec0508ceb18de2fa428e86b30ee22a0c32b862d1b1e27640018bd705a60adc36a85ab1cb6292c52c84e10e5616c4475809d00ae294434c871313da14ec23489e3034e12aa04ec64b06461f641f681c10a2624dc503803511ee37846f4405594b624f429d8a56806f08144d987ae801f001c1e18003094a010c528864505da0ac4060848b091e295c54b853b00da1c4c2d68333083a064c1b1400380060ffc52b400394a2003c52d8003149a24f429d8a56801f003c52b403594b2396c27083da801f37845288827000605741e2862d149a292c03680351c9200ac637816f1b1e35ec6758c5b05b2192c344862717d22aec1aa8a8313b20dbc3ec834f0142195c2688e090b561efc49b803714a2209c001815d078a25ec01a8e49005631bc003816f1b1e35ec6758c5b05b2293432586890c4e2fa455d8355150627641b787d9069e028432b84d11c1216ac5eb8a4f1496043c4d58699071a0e241c788cf001e001c1ba8377093a087c3b48288801f19cc1228ad10962296402a89f1079a05f4226800f06c100de6e584c1092a138c382811b0e5a1f546d288e3004619040d5803714b2396423283da806f062452781e30a6a0fb424e855101ca26cc24785670732058c01b403594a229340018057104e26ac34c87130a7611a40d388d708ce12aa001ca571b1e35ec6758a51005631bc62d82d9149a192c344862717d22aec1aa8a8313b237340018a5b06260fd405086570fb20eec3c9871308ee1ecc34c84691c9226ac413853b0976069c31c816f1312279c271879b04661f541a086d91bc2047c01a82850da6296472d834909c206e2001cdcd14aa35ec52880a119d600ac6378c5b05b2293432586890c4e2fa455d83551506195c4d58d8f0d32001c5608a571c123784413836f11fa19b466083f50fb22f5c0b78585000637a472482b1013a060c52a80070562127410f876906c1060e339824515a2136c258852f038a0f340d985dc813b29540038a57104e294452685c706ea0ddc3c9871308ee14ec2508051013a296410f843e81e703cc1e381a082670a44528802b18de33ac18f8c8109fe075c0c28183042904ae02984a500860b8c1bb83c306ea23241b082dd0efe0e1c1be835106a60944099812a80f70fb424e821f058601ec1b041d5958a37846f441c1949e15445378da51b4e238c47281e31306172c290809701ce09fc2954007800e293a0aeca5711fa160a003c00714ad0156637851d18b609845418d7b0c8629346c787d9058a330452d858f05621da201bc055086e0c6c2124007800e00dc01dca510d3213aa013c5b9004d001e24e803b008607042488291006e047c0ea81c115561244528802b07fe292c003803b00a60fb44d186990f26109c2638a6305de1f9c15987610dda08ec0ae822d045e28f436e87110b86251413e41d58382124401d8043093a0a4401b811f14a20ffc52580070076014c16f8a43033a14d426141c194a20b7c01b811f07da290c29a8522810f1fdc47e897b0b62154c043887d047506763c9842703a900ee52883ff05be00dc08f8a4b000e12745218a4d0f26109c01781d5033a159c2b281c1093a047c293803a8383130c2a4803a833b294401b811f05be0fb452185350a45046e6f488f70e0a1cb4369834b07f610ac20c83268077294421382e307fe292c3fb897b0b6201b411d82b310fa0a0430084bd10f60ca41968100805f00940194007806e047c1f682df14a2290c015834d104e23f42e1860d000e00ec01782e7091e046a017c03714a20b7c41388fd000e010c54e84fd093a144434c802f0cda16c423380d386061e2c3a582b310ea0bfc11d89c90c8e11a42f980d282371d944138a9d11fa1fdc28889a30d320c9421089cd11621df410088b90cb61bbc46c89a911d2097c1ea400794a229343c98037069a16e447e882705be047c5218699000e0b9c174848f0eca0672003ca51006e29342138793104e2a741a685b90b8623f424e851105be047c52183ff14961a640e081d5033a159c33685b108ce171c46c823b02360acc43e86010b46154c1b8836d13fe130c00389da833b1fdc4d18487033a1f144a7820112ca0b520eaca2b148e1d920e0c039004a0bea0d8c5a7064d068615c85fe81c7372c52883ff0e2627b4316815f1496296443989a7114e12bc02183170732038a028c0510cb905a6528802b18de292c0878be919d603ac27f86db03ad038e02183ff11fa038c41385b3062a183419680fc82bf29440158c6f07fe2f5c1698a5917d214743598e5b014235ec6758a4d02de1dc41b787c10b12392454184e10cae0fd423986d5155a2b141a08a070e2e0ff41ad832707c239c41a28e0911ed054e675851d0ee22a0c1fa836f17ae181a096ca510e261a043c983c701e6117c0d8403794b200dc3ab810d94a2209c32e892b125a1a0a069c8fd104e26ac18a87a703ee0f4414785e305e501b652887930d0223f4306845f1052208c4e4403794b21d5c16f8a510e2627b40868639006e20c4219892b0d0500de16f806d021a04b44f68a510e26) (q (ReplayFast.packedGroup 6 0x9a02aca5100061c4c40e8a59097e1ec457a82b9149a262c3c9818b0a7605fc366898100b61b0402685c10dea01144084027804e0dd428b8054804f15442c981ed004d01562dd836080a3013402d403b832a014c52c83f70aa21c2c0f581ed0eca0d8415e81a305420fe4291899307360e5c1cc82170726174c3ae833d092e0a3201ac5af0e02009e1f48764801f000c40988fd14b20fdc2a8810f14a200ac6758de11c122abc52a8dcd17ae14cc01a88f30c1a0f0c3bd8777001e00ec2478491090611d422780270d6a00dc2be402794b2138472488130f5226ac63784990f622fa435981bf15060cdc6c78e5b1982293462d832f0626129c325845b0222169437880268077294400188f30ef6003c52c855108dd00de5098360806b000c5578a550a4a2962013c81311fa396c2ee87bb0f7e06d449b8605140e27f425c8034801f204c2e387b30f4a2bd44c68911059223d447687190935001e202834500a9000e528800f000e000c527400794b61c4c2e2400394ae003c01d8a5100560ffc5258007006e010c00780030d320b8c252805100be001c001803707fe292c0288a5505c6010c3c282b900060b8c52883ff001e268c41388fd0b6225ec3fb83c50e961b3428d8357065a0ca414688610d4e0a6c013405f841e236402f8a51001e0fb411d82b30ecd017e52a89a314a21a6438786610c8e0644214865f0dbe1ce439d81cf09990146029837706ea0ad420187650256131402f403794a2003c01b8699062100de5288a4d001e00dc52b80510aaa1544043405194a2295c00780030f26001c03f8a4b005e067424e83ed05c6109c03c8a51001e06740368a510056003c21386990006292c04b80630e222514028407992f608ec159860106ba228420784f30a4e14b411a817104fe0f3a031ca510f261d2422f807280bb0acc11d405187fe292c52884270d320a6404b8073041e0b6c46c87d30e8900de24e83ed00060b8c5268a510f26003c4d18699000e29541e18ac105621e044598173043e295c2a58759033a0d841ff86af123a25945258a01006e03dc37480790532022c11183a30aaa1c0a007ca5714a2003c52d8003149e01440018a51001e001c52d849d05c61174389825307fe292c52c869900ba29440078a5b0e26000c34c87930a76117c10480f30aea295202eca4d0086172452a893d03d210cc2f5892b0aaa1d1445389ad041e05d41cc89690c1e089c15c809d02b2018a028c05d0b922954071883100a1017652d8a51149a14ec32e400f949e01ec02e8a5714a200ac00780030b9229545eb8dcb14b213847248c6f07fe2fa428e8a4b021e382472d8631014235ec675862d0182003c00185c914aa18b403d805d14a200ac6378a5707fe2f5c1698dcb14b213847248be90a3a1acc525810f1c12396c31880a11af633ac3b8815306de2a0c321865706be16ac39583d701660c9a060cc5d04c22a0c32b80c10c860fd41af85ab0e560f5c059832681831c1c0b440b38b4e0ff450389371bc21efa03dca5100ba018652b882700a1017652b8a510056001c00780030b9229545eb8dcb14b2138425785a91c92010c63783ff17d21474525810f1c12396c31880a11af633ac17183a50732378431680c1097e0b8c1f384af0aa2143405984f708aa12cc03d82a902f2018402e809d10a6036c13383c1049d03060608a57095e010c134806d0b620f1406a40c198ba09840b48a830c860fd432b83730f7e16ac49b872b140e00d447b8de909c6330462e8132813b052c048805d05a101ee13f84ca80bf014c171837706ea0ad406587650ace04aa007ca51005631bc52b83ff17d214747048e5b14b2000c31880a11af633ac3b883131506190c32b8e4909c2003c02f809d00f6003c0018a4d14ae03446e5862d02bd02766f0832080f729440158c6f1af6295c1ff8ceb17d22934189805f001e29642708e49014214743b88a830cae190c7048e5b000618c452a8dcd01a211aa02fc16f0f81003e52c84e1000616a47248d7b14a20284675802b18de295c1ff8be90a3a29343b88a830cae0c4c3c985511496001c7048e5b0d3200bc1d283991bc200dc52a8dcb0c5a0fd4088800f0f7e16ac0ea8de90e56281c47b80350e2602cc0c5812d08be017c04b82890ac60a5c4d24037893a0b8c1f3855107860dd4560812f00f627c447087650816112c11b8750801f295c1ff85de8007000c52583ff14ad000e5288003001e1a64188400394ae00dc2d883c5104e23f43068a550c5a003c0868a5909c20ffc5f48e491cb637847048dcb14a200ac3598bd7021e003c00180431b1e02846bd8c6f19d633040df81c315061ac432b84ed02ce008c14d8399102100de0e48002801f293c528800f14b61c4c01b8a5110b100de52585c514a2003c52d8a59006e295449e8433125621c201bca51001e001c52d87130006295c32280c10d3e0f0c1f284a511fa171c17b89110c1a0b242d683330afa0174467400f8006003c01b8493094a010c1484037806e295a02ac445036100de01b805514a22954233882700061294021869912f616c42d084fd01a62a7201bca57006e001c06082e90926000c0078827094a010c47e85b10c1a0f1407c40378f72209c47e860d000629641fb84a5008600da02ac00314ae0ffc0e48a4a801f003c52a8a510f2601fc0078a5514a2) (ReplayFast.packedGroup 6 0x1ee1738968809f1fdc1ef8597023e013c050882300f503ee0158135026205942a280fa80b732ac02d40d181a2001a09bcc6f0c0e07ea099ca07025f1cac08683fd025704ac193412d818a001a001c003149104ae34280470b4d03360668a5a800f011c003411b808e046a092c047059d047e27d8a5a823b011c18c410d808e0f5a05fc047017d041e023875681fb011c26140fb8a02296a07cc0470a3d03de02385048013002452d40a38146296a079c4d514b502c60588a5a812b011c04a40f1882a296a077c04708dd03ae023879e81cf011c29040e59256296a071c72914b50386023843881bb24a452d40db925a296a06ac72714b5034e16c82d70909034653780c4819f1dfc3f340cd94ae247c0238a090c7e08c42e282bf128a282447e87f70b2e01ec2674047808e295a065c289010215b2062cde10c5a29b2060c09101b902ce053820b0511011e0238a5112f6187430f82c90cb9011e52780b314b229440238a57104e0bda007c00f149102ce5288a57104e295c47e8a49001e1e3c2c182f714960f1405d80b305720fdc0f185351492021c02f849d0d2202bc1378269150a16040458299020e293440889350d02027c125865f0dd21b9452a89d50a2902ce52b82f714921e3c52580bb11fa160c1e281e30aa2021c07380af87ee127434a405f931e017a055c01f00360a9c12040a9855a0da430040a194b6101c287409d899e296a045c1df0189021e084848080ff29343258c6f18b601fc676861914962fa45eb810f0a7d01fe526864b18b60b643848c6f0bee146203dc247116101e64998a5a80bf03bc07d805e80e31c9c0c6406d83ca260a025c04b14b5006600c801f00420382024ca4d0092010c2b8406794aa0d840e9406391de204c33d405f893a05f202eca5711fa19ea02dc423009900de01b8143083d015e52d87290cc501563b8832a80a7014c524402b80562922029c26f04d211dc52640519506363c4ec81ad156e2374211404d95a6155a024ca4d02ee29341348043094a13d44438577033500f6525810f067e2fa40fd80eb005631ba01dc53505f100de05580ae805700ac5284007940e001a012ca4d04d2010c3c1400f949e000c0c38a510006003c0128a55088e1104526403194a2207429d80a8804b1004112400f801e0ffc525400f8006003c52a8aae801f294434c8195004a00dc0298403001e294410787d70176187c01e80470a66127c02485670062243c026803b03ca2724000854f0efe1d842748137055e0c1c14683830bfe08b4261403b94a2003c10780bb0fae0134299865f0e9209bc01d80010b361d140a38923032100ee24f8533032a014c20182b50a9e1dfc3b284e9027604dc1578489033e0664183828d02ae033c01d403194a2009401b8053032a100c007820f007a187c29980310e1e2724000854f09d20acc11d4031806e003c107803d0006197c137881d14a2003c3a48025032a14cc018829704b6051c49181908063127c299819500a6100c3a280670002153c3bf84e9027600c2024ca45152e0a5c02e403d806e0094029847d14b100ee1df839104a100de5288003006e204c47e87f709b20094007820f07da127c01d802514a2000c01b8813093e14cc1f6800f041e011c05d88fd0fee1364435847b0b861e84078837b04ae03f402481e50b5e15e42ac86f9007a01c41c3818f08390126001881311fa009407883ed06f6003c10780bb0cbe09bc2ac403b80761c3c0d28837047500ee528820f0176204c47e87f709b22194288865f08d209bc3ca8305137227fc4d8806703de05043554037804a127c299800f14b21544528803b041e02ec1fb83c30afa2334338865f03ca14142d7848f09220e2c01b403b94a2083c52c83f711fa000c40987130cbe0f0c03386710a66127c1c24025800629445268681001e1e4c32f870f0e2215bc0128a4d0d020cbc52a88ef0f26160c47f8a890426262c02b874515ba09242af403594e20102012ca5100062934340800f0f26197c3878a4d14a21a043c9878107ba23f40d2400f804a295400188ef001e29443d987a515ea00d424f881d08a219941b2867911f21dec46c87450e3219844e3846114ce0a7c14385f3028e033439a82b3083500d60078035000500b622d8a15156d00961f68025032a003c52887b10572000c01d804900a6127c4d18a4306ca1144544802d121e1d1405d86cd11b2198402681410ae5012652880030076003c1f98a4c808318c423c403b804a00ec029849f0a660fb41e182e305620b0c4f8804105760d8408e403b801e000c01aca51149a1e4c57a881d13161fc446c892109ba1032016c03506ea0d843bf86b4804f187c1d5402594a2000c00789b1102623f43fb84d909fa2bd42e38569107e2602007ca5907ee154452887b10572000c00784bf00a229440078a5915ea009c0128053007600d41b084910d6900960138533001e16a452c83f70aa229443d882b9149a1e4c0248375004a1414247849108ea00b452c8551004e0fdc52882b90f62003c52687930b5201241ba80250a0a12441f5402d86c20244016405194aa0d94544890f01761b34028402594b212fc1fb855103da1d942fc80250bfe16f2024c53307ee154427787010b5e00d424884750bf200b602485ff1385009e0ca800f0b520e941cc8a5907ee1544016805500a6)))) (q (q (ReplayFast.packedGroup 6 0x292c1cc816309be027a067ce091cb60314003409f94ae292452880bf028e09a4526826f0dda19ac04f896710220f140ae40c7949229441348a4d04de1ec452b8a510d1a04aa060c7d9126e0342051c49d08b9015e52b804f0146047a027c3df11fa015c02740bf817e00140268a58817f030c32e40ad8c3226d200cc1e3003102a63168aa6812b0fd436a404b9bc2012a048c14504d225ac056404d94a21a64275403d8c3201d2002c00503c6293a002ca51015200f452b800f07ce1a740028535149201346e5808f07860ac4170820b014e183c2ae809106c200fc34a828d05a2038425684a9076a153443d404d9492295c026803f12f6042405d8811078a16c2026ca57001e29240268d7b007a043c5288e4907ce138410880950ba102a652585d0812b38246f080310c5a29242298ceb14ae003c6558bd70baa0b5c3b88a830cae04442d58a5117d208f41fa87bf126e1c5c05f810d018a0ff42718a0700aa396c0a1404d8062150a01eca4904d2294434c8ceb07ce378429a84e1149e025452b800f1956316c16c82d70dee2934524810f1c9200c4316882711fa16c42e884eb0c1a0f145eb8be902aa396c043823d04c2013407786e70702372c09240058062150c52883e70062292434c84e1000a065c01a8a4e800b295c00780310ba2292c4bd80bb0b620f1404384eb1cb62f5c3168e4914922fa46bd84531b1e3824637867305a612c434a8299108202a4002803d00aa378432b86430fb20d3c1b380c681030ac41e1808f0a721da41b080810d8602f2037c109007e01bc05cc0bb102102a652b8269157a25ea051ca570c3a25ea042c5d1149501265248a51010a2674024803514a1012652682690086209c0ae83030ba225ec52580bb0ec6012201ac68d0069021647e8a5680c337843df405598de05ba01ecc5b040e33ac0018cab0079011e5248269002205ec05c855d01d900d652b8035008d002649b8a6f0e5604b2001ca570006015426488f50011012e1b983bd0c5a139a004ca510d32000c40a8a5701861c6429b84690012294429b8003099223b40254055801e295a022cdcd1bc20ea201eca4f19820f22018c031007a33b40308a5a807b033c0608c5b05b22934223800319560b5c37b848515060cdc5248e091bc235ec4d5864b0062363c7248a57104e028c5eb896105ee037c01e80db01ca184a018ca5701822934528868d062233ac0608c5b05b229340188cab05ae03645f482cd0ee22a0c06780551492292c0878e0914a21a346c78e491b9a296472d84e107ce01140608a4d088d01166bd869d13b22f5c567813700a21f640548085036e26fc0228cbe81b3216452840cf94a221640608a4d14a233ac0678a57006229246bd845318b60b6465582d714962fa408782cd0ee22a0c32b8a4f198215843d589bd0c8603644fe8bd70bd903660608a4d0d1a033c70486311af639243e080850621031e2d580c6819f030452684468063000c007803114b502166e68a591cb6138404240a99b9a138c3e08233077624dc05440c792be04ba061c0e501b61d1403a40c194aa295c0de807481530d04099408b83c6030a044ca4b17d2043c0a7407d8182292a03bc2690086183c04184af0272033c04883cb03b901d641382f680df209c17b40698d1a09a45264045801e295429c88fd03c6209c121808d02161f3c1068147008a154452c89a10f6a2924045806f14ba193c46c8676808b2954007808d03c614e4121820d028e1f3c0858531104e23f40228a55001e02340f18539048608340a387cf021623f441389a10f6a2924045806f14ba193c46c8590808b296452483e7023a09b407b866d10b2011c1e180bb00d201d41d983b906fa03640b580c7008a24c425b406f94aa0f0c03781cb0622018e10f8360806b209c70488fd001e078c6c78cab0c5a29244bd85b108ce018c2e888f1117a2f5c05d83c51af6292c5f485530baa043c16b877101520224034807500ee03644298ceb008a0154541823d13b200d44d087f711b20f6411f85350572073417e85a313fe09d201acd8f0fb2292c0f18a591cb6142c637816f006a39241ac810709c216ac1c08de10e5612543df807c815325ec05d88270b620f142e88a4b11fa018c0438a490152052a03ec937000d011e42c8a4b11fa209c33d83c50cda02ec52486e702a6209c47e8a4910b2292c373867b02ae220c2a9853903c6056447e80631af6363c0078cab104e2f5c2ea82d710b2292c5248be90ee219b40de8c5b02aa01344ec86f7066e023c46781950712011c1208a590b4601f42478338808f3784524810f17ae38242758a591cb639241f3869d09c226fc0238ceb047a1f620acc0fd023a13ac52c4157904e23f4524808f0a7219ec1e282b10745054e52a8063010e052c27589a10fee236405480af0aaa08020a5ca5907ce03be52c80af0d2a12c427240a991fa003c0f1882709d61ed40e5853501de104424780a90519050e275868d032d04ae30c857e804b2934012876680cf004400b8066821b04ac08683d28283096452b40cb8122032a023c459008e0c82042c4f1008e11aa03ec085149100ae015807c82771734524406380c6295a01bc0371491021e0438a4880e329440388a5a805f00bc5244137838e04da06ec0dd057d04d62e78058806b00d423841318bae0162050c00f0411) (q (ReplayFast.packedGroup 6 0x227c15982a70106251c11d400594b200141fb800914aa001c29a8a510b6225ec2e883030176017c525400994ae294405f83ed10de04f4158849d141a14d407a8a490786023c003800900220ba401c821f063a0b2c082807c8013295c52880bf07da21bc09e82b1093a283429a80f514920f0c047800706c202f40898009002a032c042400994920f0c52b8a51017e0fb4437813d06c20024158853501ea127414483cb14ae02fc1f68007001e14d45248aaf053a0064527400994a2292416f8a570012292430c800f0026023c0038a4b06ea0ddc059401394ae002452486191496023c00381e70026029c1b0401385be2922004c00903c6293a004ca571492003c0478007041623cc0188a49093a018c16f400782a2001c05d897a800f295c52880bf07da14d402580e7000e154452740079492295c52880bf000e0b9c153849d07da003c025806700262abc4848bfd1af6363c3168017002203ac6e5853501ce15546f080d703f200dc1348c5b05b232ac16b85f5149a33ac5428e491c12296472c804901a6168c2cf8bd717d22b3c5418337117622f404d8207047a014408880b50fb202a42d589bf04420022009ca4914ae001c0338a51017e09a452682e70026295c5248a51017e12741f68007054e283429a804b01ce058403382e704ca09b4049882b0045004e52c801307e6028a009ca4914ae003c52880bf07da14d401b812119d632ac1348c5b05b20b5c526800700ce004c3b88a8309a6192c637804b0c5a005c00880eb1b96127415380e71bc2035c0fc8cd505ce0994136826f1c92382452c802b17ae05bc5f480890cd20f8c088802d0b5602a449b806f1af61804271876b197e0d1c08d404b94ae294405f849d07da001c1538a0d0a6a159c02580fd0bce05842178a571492294405f8067054e0b9c24e8a5914a209a4526826504da015441583f30c01015601a8a4e8097295c5248a51017e12741f6800f000e0a9c506853501ae051c03382e7000200dc1348a4d04ca09b4011804b14ae02fc2b3800f10560d74225846300ca29643a288d9134606440fe8572809700d452740238c022aba003ca57001e292452880bf07da14d401b849d150a012c5248269149a09bc0158a4914ae003c0308e5914b2294405f83ed0a6a00dc52580230732001a025ca5505be0f0c43782b106ee04f41d18289079600e418e8a1d1269012652c8a57017e0fb429a80e70826155452785a3009222dc4d881fe8057161c52b400797ae2924525810f14ae003c1348ceb17d208f462d8acf1cb2296452880bf00960154530802b149229445578d7b1c9238246f0862d19d6295c0078cab04d2316c16c82d70ee22a0c2698669094616ac6c78ac30fee23f405f849d07da2a1423880a9126e281c034872d0102125400388271342074423240559492294452c804b155e35ec7248e091bc218b45eb8a4b021e295c007826919d62fa411e8cab18b60b6416b87711506134c33484a30b56363c56180bf093a0fb4542805508e202a449b8069012a372c10f8080812b39245248aaf1af618b46f08a57001e09a4675823d18b629347048131012a046a034cd8f0fb239247048641118e1f546e5833b0235012e3168de1149233ac52b800f195609a462d82d905ae2f5c3b88a8309a6292c0878be9047a19a452880bf093a0fb45268e491c12004c1718631005e01541f1804b0b5601a46e5802d015224dc0378d7b09c6046c2d8897b012a0c0c01f80b8812b192c6378cab04ba0d1c660406f949209a452683f314a101a652482b102e60202011ca4919d6295c0078cab04d2316c16c82d717ae1dc454184d31496043c5f4823d0cd2294405f8a4d00460b8c1f980a28047295c05f849d07da0ab450681051492008c55786008047363c5618a57017e1274010801d14ea008c1f68a491c92382417480811b96012c35b8aaf0b5602a46bd872b018101867248e09149233ac52b800f195609a462d82d905ae294405f809304da14d424e826500de05b412781f908960cd41f689c513e229540638be90ee22a0c269803702422f5c11e866914960e640938d7b0a8e0aac6fb8dcb012a16ac1fa806904c6293c6608235013e17b40ad8c8113fa31bc1a384e300c224dc6f0811a8127159c2a680f880df295c0078a4914a202fc1f68535006e2a1406883c100de0ab408c80db126a292452b800f14a202fc1f68535006e0ab408c80d90782051c0fc813d0512204431682b11b960acc5248a5100d2295c09184e1001e32ac1348c5b05b20b5c05f8ceb150a09bc7248e09007e0c2c3ac80af17ae35ec4b3896308a602b43b88a4b17d22a0c049823d0cae02d41fa8095022a02a42d5810101fe239c49b85c30572015438b86d70afe138c06786610475036e5248a57001e294405f83ed0a6a00dc1568119078212742c08811007e1a44527406f94922944068806914ae0f0405f849d04d22934542826d04de14d4413876901d20cd40a381f9022e24d414480ad149620440378759015e262c4b18299012602d408a8129020203fc47386010b860ae417181d90b39036652483c114ae294405f849d07da2a1429a8a5505be21bc1588377027a0e8c21f83cb02521662068ca4914ae09941368a51017e14d424e8269149a1eb41278a650d1a295c5248a51017e1274007833507da27140638535006e) (ReplayFast.packedGroup 5 0x40c1414017808211c2008c00300a20282001ca4f14920014637803d17d210d4294851d0032192c0108c5b15760d5427c8343198239242b08a4b021e37345eb822b0cd2000c2f783e3005a011400b8023006e018c00280190d0223f42cb802f05b608a401280670022115a00bca5909c2005c524810f0bde32ac115813519d60bc200bc2330056292408780050c962f5c6378cab0ac233ac1a38d7b1026009c00b402b868237846f48e5b1c92105c503803b068a38240354023949200f4525810f000a0064325802118b62f5c5f48c6f0bde32ac01580750ef6008a015ca49007a2fa40028c6f1496043c0108c5b0032192c5eb822b0ac237846e68a5909c200ac52c803d14aa150405f8031017601d2018ca49057229542ff813a805701641198de91c1239241a08e5b000a31bc49b8a0700a200ec0d4834519d602940354021949229542a0808f149e02440014019949e292452a8a4d0a82023c0488002802f171c0264005949e001401e8a4a800b292400b800514b202fc530800f0022281400c86830002007401040059492001452a83c3011e09ec00b800f0022079450280630b2e00fc018828b00561514159842d0746168c03283b7051a0066524800514aa023c00b800f0022233c47e8508800b006452c8017002200fc002804e8033292400b8011003205345248019002e02fc530800f0022015400e80be80ab008404383c5140a0172010ca4902b609ec0f287bd037601b404c80550511006600b800f00021d1403a4017949202fc010801700ea02ec30c8a4b14c200640f085b5127e02ac24e82a70732015c0fa82d080af07c40f9841c8033006400b815b00ea1864525827b0176008411c858b010e0f14413805c803315540288018802f005c52c4021949202fc010801d017d008652c8021093a0ab402b883d074e044c506402194920f0c52a8060803b008400e82ad0481019e30f861d004900e652485b5027e020c1f782888067292401c803280cb2954046875e80af001402b4063800a0f7a030c0050199015600280fa80a30014061404d800a02c2025c00500e101260028078807f001408f403b800a06ba01cc005019100de00280dc806b001431c4031800a143a017c0050292296a015c00501e5009600280f0804700142e24019800a198a00bc0050b89004e002809c80230014071400f800a0352004c4d10089001e3e08aaf1af5001652b800f14920014526803b000e0fb4012400794ae02fc528400594a200140048a550ba2292c5278007006900160268004800f295c017849d05c62924002800914aa0fcc22e8007001e14d410e801901160d7401f897b0c02))) (q (ReplayFast.packedGroup 4 0x2fc0068a49000a002c1cc80430c3a02e41e28001052e28142364001800a02fc005861f00120f2c023828900020fc40098051145d00360a0807b00ee293a005c00714b2007405f4009800a001c52c80bf0022002414a8619009609e2004ca4b1492020c1f2814504d2127c1878009149202dc1514009802a003401c8a4e800f000c030400580ea000c0308ceb1492001463780111956002c1868c5b05b2293432586890ee217dc02d834300fe19a430c800303020f8c00380170012003c0548002801f292472480bf1c1216ac0018005002232ac03f8a4d0c96316c30c8c6f0302001c52c84e11cb6292c30f8937140e00ec1a28a4f0032003c00980010042031409a8dcb093a0ac4171803302e600a421f86e707020bba010ca490022000c0288a4f0ac233040028cab00fe29343258c5b0c3231bc0c080071496043c5f48bd71c12187430f821b0b6215ac19d8283111e372a00cca490022000c7048051149e15846608e5b1c9224dc52c84e10b56281c01d8345000a32ac03f8a4d0c96316c30c8c6f0302001c525810f17d22f5c30e861f009200d42aa8019149201440088003145e293c0028a4d0c96316c30c8c6f030202fc52c83e514963824655807f0176031409a8dcb093a0ac41e1805f0276015c029809700e5006610d85b10676) (q (ReplayFast.packedGroup 1 0x40028a490022001c52c81e500da10442aa805106fd001605f800714b20014000801f00360b040288a2e801300f4525400194920014021800714b2) (ReplayFast.packedGroup 0 0xa5714a2000c2a18009149e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000848000004080001000000000000020044020000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000848000004080001000000000000020044020000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000848000004080001000000000000020044020000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 86, 90, 101, 156, 175, 182, 207, 210, 215, 228, 235, 250] 0x400081000848000004080001000000000000020044020000420000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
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
