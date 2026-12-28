import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1558fa)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x10f18d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c31847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1111d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b9)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0x12789e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1422744a88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba35462855)) (.fork (leaf 0xf21d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15787e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc598a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15687c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45288d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe61ac31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec39833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x63e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x10218428821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x10e1d1)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(finish h)⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc53897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bd)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1111a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1121ed)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18bf102ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10116f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8a1)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x1a224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469853)) (.fork (leaf 0xf61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639c71863)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b5)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x18620c21803)) (.fork (leaf 0x1622b44682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1021c436851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x17a2844e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x10f1cb)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1141df)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722d454839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1568fc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b3)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45282d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x185703604)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bf)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18c7112ae)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102169) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x111197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x79072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b7)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da39471865)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x337a106cd8516ce1dcc6c3420b9c1608dc706420999ae19cc66c420780020ad41358262840b2a3461b8a868407297452141ab87da0f8c0d586b884033e742538f9e83ff1a1c2fb85f283fb0cbc19280b283d307dc0c841e596de2b8c61d8aea82030d1c080402b817200a403e8078805300a4015821e83c700dc018821e83c315c45b641dd8ab22dba0edc75d16cd02563688095039f1b7405a41cd90d209045b141cb91b2236c05841c9893a127c05941c78896112405740958da2025436641c5935a26cc05a41c3843e2e6c11141c18f462d920dfcb6d093e051c23441bd8df61bf45bd41bb96ce1d543f1885082f33f9c7f48179160a2daa0dac7ab17fe1ea20d9cb6710fa1f6c42a41b18afe0d8a0d7ca5114ae2dea0d6c9f313e202c20d5c65916d506a66e08dd6834f300436b41a596ce1d3c42c41a3895a2de20d0ca3d186629020cfcfd101a23f4a0cecf27074e3ca20c7cf9d1f3e297452f80b4831b3be4787418b9ec603347b241859fe606120c4c5570ade2db20c3c34907a1034e0698ffc830b034c7fd4183939e103c5b441818aba2f0c2a9417f8d0a192a0bec5730ab105ee7ce84a11f3d05e67f385811fd1034e7fb80d31ff105de4298c2d10b105b63f087df016105ae5f183d282d31d4c5b3886711021a2459f885282cf1e8c60d87a482cb0c445b4415182a22db20b1c55716dd058615982ad015d057e5b6846308d6011c24e80b282bb0e941d080b282b7071c5b24153932a054a0abc3eb07a605561a98355015d054e4cc80b4829f24ac49780b0829b0d441a780ae827b24445b4413b862e0c740594137a03240a207dc0fb1cdd04d607d8e6c826703ec735413181f639a2097c0fb1ccd03860708d82825b03846c0412b81c235fa094c0e11af9049e0708d7a81d303a46ba412581d235ca091c0e91ae104860748d6e823f03a46b640eb81d6355a08ec0eb1aa9046e0758d52823303ac6a8411781d6353a08ac00b1a8d044e0638cf08223031c677410f818e33b2086c0c719d5042e0718cce81db03b465f410981da32f2077c0ef196103d60778cae81bf328407a80df1925041e07a8c8e820b09e45b64103917e28e2080c34b015d03fe7408e8301fb23041498b6881f7398c0008e6481f327ec4fe80b080470ba401182f081e3331c664808f8cbe023c5b540eb9a9603146a640e99ad21ce46b540e79ab22ed46ad40e19aee03246bc40dd8d222d9a06dcd371a6a2eb468540d79a3e03aa005c00b1a62347c06c800b01e6031c69880d719c233c4681800b018e038c69880d71a66345c68c8d0b19fe33bc07c8cde81b333d45d58cf681af347c66b8ba319b1002e07d80db018e33cc0798ce501e233540768cc501d2036406e80e101ce035c0059027204a3152005c00b18c5035e06b8c7081cf039c63d40e181c2322206ec0dd1931036606c8ca881d303a465b40db818e03cc07180ed01de341c6848cf719e233846718cd919a232fc65880fd01be036c6488c93191a320403a8c7e81fb328464e86c481f7031c07980e31a36347468580f71a0633c467180f9999e331c5ce8cc881ef342c67a8ba719ed03d607a8c7d016e31fa07ac0db1901031e67380c719d103ce07180f119a5038e07980f501c6037c06d8ca3194a32746488c93191a32040398c7e81eb03bc65940f381da3302078c0f101de03a465a40f181da330a077ccab000632b2076ccb9017232ea074c0d901c6329a06cc0dd01b2325a06ec0e101ba321a070c0e701c231e2073c0e701d240948118c5281d3002c63040e781ae31ba071c0d901be325206cc0dd01b2321206ec0e101ba31da070c0e101c6408c8108c5081c7002c62f40e181ae31b206fc0d901b6320a06cc0dd01b231d206ec0dd01be408480f8c4e81bf002c62e40dd81ae31aa06dc0d918e6036c06e901d2036312a06ec00b18b1036e06b8c6681b3036406d901f203a313206dc00b18b5036663480d796ba3192005cb5918ad00260048bfb001503560048bf90015034e0048bf7001503460048bf5001503360048be90015001e0048bc7001500160028b8b000d03260028b89000d031e0028b87000d000e0028b85000d00060008b83000503160008b81000502e60008b7f000502de0008b7d000502d65af8b5b16ed02ce5ae8b5916e902c65ad8b5f16e502be5ac8b5d16e102b6567800a81572b1400540a991a6001a053c8cb000d029644e80028147225c00140a18e9a001a04fc74b000d02763a0800681371c1400140998cf6001a04ac679000d02263208002810718b4003407f8bde000a03bc5eb000501d62f3800280e717940014071800e1784002406f800e177c002406d8006175c00040698006175400040678006174c00040658006174400040638006173c000406180061734000405f80121724005405b8552001202cc29f0009015e12c800080a7093c004404d82d60012025c169000901260b38004808f0594002403d826a000201cc133000100de0588004806b02b4002403181560012017c0a9000900b605380048057028c0024029813e0012013c06f0001009603480048047018c002402180c2001200fc02d000100760028023000d006e0028021000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x45c6d941099b3236ca07fcd991b59001e00382b71e09001e00382b31de5001e00382371db9001e00382151d8d001e07f81090242001c73c40ff81fe3ac2084c21702120ab471f4217841e0aac714420f841a0aa4709420d8412085c6fe42098412083c6f44209840608346ec4203824e08246e14127822e049c6d74117823e045c6cd41e18f7a07bc11d419f96ce1d944408695109d037e06f82c881eb037c69280f5040634f208fc0df023e07846934179833e05e215fc19f057d084610882be85f73e647d642f99f363eaa17bcf991f550bd67bc8f8882673d1c09942e59e463ce2170cf251e6d0b7e7918f3685bb3be478842db9da23b9a16cced31dcd0b5e7698ee885a704ac75d40fb9c6603ea168ce3501f50b3e7048e1e859b377c6f9400b8016373a165c00b1b990b26692811e81bf0b2406f8cfc859333e46884113a002044a096cfff022504968009004823b3ffc80240bb817636da083c0bb1b69002e05d800b1b7103b60838d9c81770b2408e812d024a02ec0768d648593041c6d042c3820e367a089d0030225034e7fa80d282f33f940bc42bf9fc605e2128cfdf04a1067e7dd819e84233ee40cf41359f6a04d2099cf55026504c67a9813083173d440c582111eb9062e0c58f68856f3bbc159ced9046f3b0c10ac0ff1d5904ae73f812a825339f409441239cf6048a109ce77024103fe0038213042a39d407f8e84842b0854749421384263a8207dce4501f504667218118821b3904086412f9c7a0422003c2ad025e001c71d82371c95001e0038e58855b3894155ce0f055337e410bcde5041f3754106cdbf041336ac093c1171b2d047e69d80f4822f080c1048127023e357469c8116841308346c442039a46078667c8d0c81e332340784137991603c2089c1370226083c80741138226405a09bc13703c2083c80641e1822640520cfc19f1f9e07847e2419f833e3f6209ac1351f9a07847e14135833e3f5a099c13304223d82099c18b1ed904c609882111ebd04c60c58f6a825704ac09880ff1d1904c610a8e9a8257084c7544129825204ac07f8e8a8257085474c412984263a9a091c123025203fc7444129842a3a5a091c2131d490486090812301fe3a1a091c2151d2904861098ea281f703ec09082371ca504860038e60823304d408c82371ca104660038e5e821b04cc08682371c9d04360038e5c821304c408482371c9904260038e5a820f041c09580bb1ac2048a083c20d1b1903d607a8129024204646af40f5841a362a078c10d041203c408480f5020e085a040c8b5040501e605c808100f107fe05b81fe83d32d8c02081e882ff02e40bf42a7952a2a9c54541978d6e301435e419596c606545d88196854b2dbc2ad8be70aad05de0bb8b668547156c5b742a18aa62dba14fc55d16dd0a763d58b6485370d8c5b542998002228214bc90b16d1035606a85b4852b21545b3429390a22d9a131c00104c504e62318b6c818b031409c429186ca2daa147c36b16d50a36066842a851702e403c4033816e00ca144c00505550a162358b6c850711845b6427f88ce2db213ec46516d909e62348b6c84ef0344293419b83362d8a136c19516c501ae001806a832306445b14269832e2d8a0ccc19916c50996062870684c30c4c5b4425f86122da2004c00916a109765718b6e84b7215c5b3425995ca2dba127c55516dd046e05c864a821f21645b340ef90a62d9a06cc84f16cd02ee08d80bb1a7e34d469b86e28177093c0878d1f01b2043c68f824f017603bc6888cf9021a0824078810901ea085c0838c8b1722323206ccd0b1a1e036407740bb99ea02ec67b41bb96ce219c0dd419383262d8a0f2cb6f163e1f6c0f242578186030405742559b761edc6de4253866205741b64217842e327a087c10f1a5105e60bc8fec84a305e47f5424f821e34aa078c0f1199508261048cda849b3f1c5598fc884970524026822284933b5418f8ed6848f382c40e8e0c848b3c9c4cd8f288487382c4118e0c84771f0c0fb80b5000a02ca11bce4901d6391a113c3d1174a0f6a112c881109d08665b5833107c60daa0c0c3d717ae0f4208acab903962a12088cb6d04ea15fc231410b96da09c424e846681ef14040b984d281e71d5c3af80b081d72d9c44440e983022dba073cb650e6e0702071c76f0ee202c2070cb6d086a135c23140d7816e17ca063c76b0ec602c2005c0e70432038407480ed1ace03ac088810b0016038c07980c71a8e34d46a48cf501ee035c67b8d370d2e332206bcccf19c6035c67b8d3719b21b0206bccf119be33bc6828d1701ae34b2085c10b19fe045406d8d128223045406d81111a2e34bc0058d48843308346c840e79b4a368c10c8d9301ce365210cc0ed1ac60494096811d841a363a076c11d0432043c69780ed0222346210ccd45021e34a468f8d431a6e2ebc69a410f81da345468980f701df037c67d40ed81be042c68040df821e086411280ed01de085c06f422581e2333210cc20919b9085e10b8c9b0c2e327210bcb69042e327430a8c9a842f2d9464e805d1935001e72a80071cad085674780051d21084e74e82bd1d3d08467ab81831eb107865b68fbd09d23efa0bccb6d02f23fa40f08fe682f305e45b7420fa01203548054113a0220024809411182163414089820901e63382085c111041e03c4085420f8412)) (q (ReplayFast.packedGroup 6 0xd2414f442389d227d409c40d58ad60352210c88b0e6e204a1c7cf9d1f3e297c1c7441f808e0a120ffc60b03fd107612580b284cb1cd4132441b89d22db220ccb67167a0e9a20bc6ef0dea063a095ce39048238da05dc12b017610546d840bb8176372220acdbb1b7a36a45e08da688273bb41a68eea871f3e741c78f9e843b21ec5b34053843a014c10f427384e60a0a208c767074d103e34986950161102e0eb81d316f1046e329811a857b0af41e94409951e307c542402387c609d4011440786620ff41f2c2af07c9100e592800887ff2cac2c68a3887f72d9406381c087eb2d9430981fe87e721f434486d2860f2cf443e8689060d024e5b28ab101250fbe39b8ab114710fb602280d681e7019407943e787d22de21f2c3e307b507fe5b2888b01cd03ce07981fe87bf382c1188e0c87bb21f406c434196de15bc1d542cf859e37dc701412382ee03bc2d68b6e821b0434091412b8176372a094c129068204ac75e43d782523ae21eac1291d6d0906120887116c50a6603689fb0396041414c408d96d615fc04643d187fa0abc1ec43cf89ae139c2748b630eb60812062c16f018907f648e81fd124a03221c7c4b1071d0c4e1898b66821304dc08443cb80aa097a098cf4302610f1e4fa89ef049d0f164f78b6e8787029c05a432d887610f405742f58bea035a099c13305e90ca6194832d16f10486093812103520d446d3405d80ba18545b2437f9e5e062e1bf8f3f03150f0601a80d8877f1ae45fe86ba86b31ecc1ac43bd8eb6219c42d80358fb21f5c058402d805a00d20e6cb67039a0ede0778c2905250cb676a832d1dad0ca676b83291da90ece76a8bdd1dad096e5b3874f10f6096a01ac035043d0eae5b7824f17ca0a8a0cdcb6303362e4c0cc43a796ce0364607825a87471d8c55889f31519040e5578102805f0874017822286fb37dc1238dff1c290ce609a837d06710e867d381348487382c7068243105a2dea1cfce1b1bee37fa06fc0df058e02d20d1cf9d1f3e08040d141f585da2f2417541f183e207d45bc438f895e02cc52e838e873b0df47c2439b872e2f3c1ca439980060ec40594393828608721c7c00301690e2e45e8298871308f410e438186462de212ecebf1dc23aac10941f7963e09720f7cdbb1b7a07bc0fb80b2839f1b6c0e7436580b602ca02ec05d0c2e2da2199cb6d093a0b0e1388282843700d4016821a8193032405a424d8b5a096a107c24d066504ce1b2813283170d940c54137826e0b0a097c341025d048e1a0812281e304dc078820f1c5904a61a0812885a70d04169411781e204dc08b40bb826e02ea104c13701e20822106c13701e208321b3c0f1026e083c7134121826e03c40904127826e03c4093411f826e03c408f40db826e03c406d42cd80160b32003c137068203c40034211849a08420bcc24d02f10afe12682be826b093409a42f586ce0bd2098c36502610dfe1b38f7486fb0d9c7bb437b8d1a1a3c058430d832600840cc4225844a2d9a052cb6d01660724138827c80ff1f5c3ec8b6510f61cdc05280b1061a01fc073437991021d9c42d4377926224cc058437596c6010c11e82fe86e3382c11a8e0c86df0ad415d80ae86d734dc3718d3486772d9c3ed8b67036621f460e884e863703c409b81270352048412a8da886330c6418d8b788597092476f416b81a609440c2833a815b16b406c40ab815602b452041078b5a2dbc59e8b6681db05ac1ea400b826e0b2c0838da706d203b40054107820e002a1b4c3511b250d9e7b789f51ee104de6ac81511ab503c61b380f10bf604da1b3cb63026e011407843659e9a0d747a5433ba00e044a076c0ed0175029e0538a4080eb0cec5b2407380ea01cc36643638dbe1b845bd4095816a181c04a435f8db61994369417f8cd605fa1aec3f313722daa0b3c03b0065024e0b38b6480f7024c03d40a7814e28e21adc3fd044d012e02580b286b31ec405a41e79f4e3ea40bd8f8d1f2103d66dd81e71b79037e70588271c19036e06f80db01e90d5e76f8eb31d910d466dd81d91b790d3e79383b71e51027e5b2872d1482027c14e4345868a2d92041cb6501ce1cdc041434b9bc637aa1a3c14b04390b1e705882b1c19071679381c51e510b0616382c1015d0cbe24d832e868b1cdc55880e70107020c14e4153816a054c459899086873c7c799407b80f60a2a1a0ce71020a39ca19dcab101cd0ce67c283379f2a3e9a199c211026a034c128811d030a04b2197c49916f10286050809d101d0cae2b9824e81ef136407b432784d602ba192c58316d906ae1f586db03550c7e05e80bf015d0c56058830d01ad0c4e06c8c1d05290c465b28abb01cd0c3e0e68294861b1d943b080b082b310cc21880ae818b04fc0ac80c4861704fc0b780c486130bac5e582ee860f1d6c42d41d596c607540208194860b2db40a584e704ea04445f5828286072dbc2b781f9049d0ade01d82b683a307440ea815c860305d406c42ff96c6139c0a582fd83222eec0c942c983a20754059408d811a0a6a15bc27509ce0ba2159c24103650ab65b1804103aa09a2155cb63047a04fc0c940a58146029451c42a99e663cd40ce8f1b1dfa3c1a003c0071e3908ee7818f1c846f3b6c77842139d5e3b12097c12f0425085e7088e26841308246fd42159bce37ea101cde71c0104861018dd6822f) (q (ReplayFast.packedGroup 6 0x824123821683ff090c10b41e188462a12050c1ff16c9020e5b287370106201c40780990141044e163837103c1035e1f583d081a72da476082490769029e03e80ae8143290405380a1016900de06981128007000c01b407380e6035a096c3d71d99039e5b2887b0eca182c073411d823a04b20bec31b17de05f219ec0db01fd0c1e771846082fb0cf40be422b9e423cca097cde31bee04ba114c22b04520c6208dc68d023507860f08dba830f0ff40c34039885600e217ac68f00c20bd2169c0dd0856116a094c867060d03ee07d812881930324094412581f60b4a069c0d302490476069811c85bb0fdc16e447d87ee3c32230c3f71e1502ee05d8460823338c408c445f9b8e117a213cc0d084d0f761ee8b6688db11f45b34237846e2d9a03ac77100e90a662368b6e834f069c5b341d383a62d8a079c06101e50a560348298847f13ac11f405b852a2d9a01bc03700b5123e235827e80eb2d94308887b00e909fe13f8b6c857f21f414a427b857e3e7a131c27b04c500ce15d8032891b0d24238448b8e6a0caa048c0c100fb024403e42cd82e205bc057412f859a04ba019c171006511ce2398f9c891329547cf410d849a0dea078c0f10219069e3e481a6889f15bc196824e87df3c24244823a868f15bc1a3416b865a05aa101c1a904050f9619e83e4849b2ca445e89f107dd05061268c11089d00e606e831f021e00e40a04489880e3bf20b3c36f02cd0fee160835a87bb103c1ee429587f60a520d3c863034e0fee611810e80ef02c403b83fa890f2cac58f848596de0d2415042e780820b9a0a0c241028110e6040843884ff09fc5f6828288c70cb410342139d562da4760824904250d8e52983628767161c0b1420d96ca36a41a8820c84bb118c1d9825c876b3b2423a43ad81ba03621c8c40107210d9e7938f29075a0ed45bc416d96de16341b340f993f605b40bf80f8890738bc08c44818116094a0d3c7c910c60a5204ac095039e069a11fc5a307d208fa23fc0e3006a21f41d344418296110223ec87b006a0e9a23dc04305d111de6e2845e83c307846de44759dbe118a1d8c1f903f602ba1adc34906b501ee05e807a83e33c9c79483b1076a0eb40f84289862e0a221c8c097072111ce2358f9e88e3100412b818084431f6c20c421f843e2ec4110442388462a22237c1a90429007e01e832d0582007c0c3411590f61d9c1d387d70fb206b408a40519e4e3ca41a7805088af115c5b741a18e5e297c0d0406f8cca01ba028c9b300a10b2e1658462813f020c04f40df80760652002c413000a037a1becded06f91166215841196ce21ec2084145873a3f740a2437d9bee0df46ff8458851738ac086407d80fa0a2a0a2cf951f4e04d40a2418993ea27bc0c44287850e098a236c5870aca077211fc23f01a90d5e1ab846285e30bc45c982ee87872db42b7814b09ce0cb409c409f813e0f0a19bcb6d09ce05aa107c2f7073a0cdc107446b895e12c4059446996de0cb41a04467881e02c406bc60d01ad08de2078881044a309c077416b82d62db2109c213046d119603b81ac85d30fac174444b8bf21b740cb43078fb60c1a142c28516d9046e3ec811a86af3b045b48eab04920d5a08dc66f023510e60c1840101290fb6120810e87630d3c059835f9e4e0ec479442cb9d822da475a8ec9059500264e58008812b0d7c04a43999e4e3ca41a78399038905fe329817e80e318341f640498482219c024406f80e201bc0e786d718020d7a209ce0b0462383217ac60301c60bd40584367869203a2195cb2902050c6e5b7833d06550afe52a8a5b16f5094615f80b0830b09440c24121889610e40904235889610e418d420f846a083a11bc413046d03c621c844b01e10b7620982dc831b104c0c641178872045a104c43908960822106c43908960832166c43908960d9a06dc43901b506a622581a88257112c166400b8896002c6ef8df4800f104c22584390256001a069c23501a5061611a818488c7104c77a44618896377222fc44b1bb50fde2098ef6864b0b445bc83f707b50966192856f04b1074e11c81d3033111760d386d2857f06b439a8a38806700ec019416b829615bc09c4145846a0afc0b5404996c605140cd80490445116e43e80d888b3385c6f1821482832d8c021814088af27bc0f2414196c60504273819280b7016c02680b285cf139c17344539d7e0ecc76042359fde2cac7f84231846a08c405944518b1a2cac1f7444f8b5a0a4a226c76d02ea2d92225cdd11ba610ae3ee8b6687cf0f9c1a042a196de10ac1504285850a2edc13f418b9e5e062a09ecb69116a04f20fac041063a07d2224c39d1f2911165b6827501c1085e10b812e88872db413a8442808b17ec0228b62888715b4142413d8c2204f2220c56f044510fe1648147828e09a2093c4391a3e0dac093411f823e10e667a80dd19ed10de1ea8ecc886304c419c442b97da0772214c43506810f9e3ee8b66845704ec1158318823f047c1b543bf8d761ae41df80450482064a168c3e107cd01461d889ad00a10a6e0868e151c5507f676a81fd1dad062e0c58f8080630a6c018828e821b04ac086412f825604ba08cc12b023103ee09582d0819304ac07d4051819202ca019c0c300a200ca213cb6706c62cdc43580ee873f2db40a4849f04f10d2e70c839f048e0d2a212c5ad167a) (ReplayFast.packedGroup 6 0x3c7a174cf1305ca0b7c78f819d1dfa10b2140c2d7062e0f02135c2b50086139c13582e880370a0400d41a996d20e040d440d39d6a3b2406943ad879a0e5a189c17508310bce70688271c150b16755842c841f04c47ee820e84cf2cec201417380660eb2081c8bf155e290c04e8102804b05cc1334021804a008207bc2c50b5603da147c1ad07f104ae5b583e3077100c65b68b6b0ada139c13a83e3051e00c41578313027604ac02082f2806309d42b68030885b3acc1ea43f9955e0fe21c5c92b07150ee65b582750ada0a3c01883b888530fc45b7429f8b1a10bc14f43d585160f52147cb6b04ea15b4147442186de0ada20bc9f5089a133c542428596da072414241ef882e063c37b81ee882b09d41794289967a2dbc2c68424815302a41444267886a099a205c0b101c609920d2c1a516cd0b76121831705b900fe059813b007d0576084815d1b2900fe1f5803e87ab0c1c1ea831788a63b22176c31704e20bb2146c06700d21f94146428596da10b414243f9839610221f8cb3d08ad0f5e1a48b6f06622dac5b38b3d08ad06fe4fa842f09150426084847708be105407f415f837e057a1dcc3b905910ebe1508b6c87531d9c3ad837516c900fe01f830881eb085c07a846e86cb080c13e8120867b0b241d483af0815069643381a484fb37dc23741f784f22f2c13e412b88860c4c1b240d98ece036206dc0db08ee117c20a833c819304ac064411783ee045a1eacee508c10f06772847c85bb3b9416e42d79dc611f2158c3d705ad0a2e1eb8ece842b0f5416b41199c2e0462090ce17051502ee05d8dee801702ec005411f82420852084c11f021104de08f813681b7036c08440a784ae029a133c2b104cd05861e08b66829b05840a64315881e0c521c5c9f107150eee3b383f085470a8c5b742f588522dba14ac06305e907b60f68b6e82ff24cc0bf401980220eea00bc2810031002659d8008801f003c00b40c9859e0fe406440f391b603ca0fbc0db026d03ce30680f283e319c4594842083db2cf44f781f6834f2d9c43e81a682e70a540b941eb83e207ac0f68366871723641c543f190f608820abc2b902ad070e02681c285fb04142474151848205443c382fc86b30d645b2425d96ce1a2419d40d381a6097423a410196de0d242d5829e814f0404053408d96d60fc404643bb96da00541dd445b96da07ec1d883bb84d60f0a0bfc7e102fd06c65b5808503610ee61dd83b908150bf617e8b62889f3b045b4824905b5111e13880b282bb2d946d3825502b90fe6191848287eb217c4358b7a876b139c3ad8b62818b111c06242d996de093c4fa843507690a8e2b7842f05450b5e16b82d908a63b321accabb07e903fe08f80fe84c319c44e386d8845f2d8c11f83f883b307643d7415d9b6211da00ec36f07d608ba00dcb69003600741304019803a00640ae4289947a311451d405b96ce21f402d426f8e9e0d62130c3fd04c103c66d48b6516c63654078415d82ba09bc1444423967a2dba128c11b04a1107e37089c10da500265918887155a00221fcc40b033503c61a880f087273e741c78455005d09865b482af04c10bbe3b38ab11509008601082ee84cf135c28084d2843309d410c426384ce098a143c3fd07b5012e017804a828715bc1c940178286005c1d8856f005d053619680af029a09ac14343c190f60f02155c2ab16c502664078099100d0ede59480828697106c1a584d716d90ed65578a84873f105c0f740238572008a11ac5870845048611a812116c50dee5b6839f17960dea1d6c10108e10c56058860b06290126431804884e709cc5b64115822a2d9a13dc0e304f50a361468b66872b113c5b742bf81ba0afa17ac06505e9064e433819286f70dec5b6422d845a2d9a18dc31b16dd05de0bb8b6682fb05f45b7437d876e2d9a186c3b50759046e497811a856f0f8c15b42ab80860aaa17ec04305f9012e13c804b033104465b6814b09ce044217ec2fd16c5098609d816596d205945cc826081ef10d407b427388d609cc059417382e62d8a024c86700920df2025c30d009502365b58275011908861108b66834f069c5b3434b86962a221c4c3b516cd03ae0758b670fb60e9a173c31d05cd0e0607e88bf0729057e5b680b304e2057a1bec1d50165088e11c82228697311454343239bd638141a5427b8396119a13bcb6f0ade10bc127418b8732062a0f7c27b1f39077e191827681eb36ec6de81ef16c609545b280f503bd07de5b787db03ed064e5b182410296064a0d4c39703060a5a0a3cb6302ba07440a340f1823e04dc6d8847701fe06a41be8de31bee03c21bdc149093e09f2190c14b07110a563ad8867052a1a241db4313883e04e2114c317063a08a2116c87d0625082e7058e0d0416104c116832107010c4e3ec8312845f0c7c1e94229845e08a21acc3590f5d0a5614a8b3d16dd0a5659e834908b62db2149c8bb05290a36433837b0525077e0ef80b284670fe4146417790ce1a240bb422f846608bc05940c583f20312244c8091852202a03cc1fb00f1116e2b784350d12219c2d5824f10fa10ac02d44238b162de21fbc4891f390ed62d68b3d16dd05ae0b58b6c876727d4542431b8aca0eca163ca43183228fa0decb3b0379091e01780b2834f1a240d342439dc60b72097c217048e04ba0b1cb6f085e16340b14209825e)))) (q (q (ReplayFast.packedGroup 6 0xff41a4823f02960abc2b78485053201dc2c58165063208a411140ab96da139c344845b015605c40c940c396d209247608d0b026e378c05d8e211b26042406482db0646120c6f58b6d000a16b45b3868916c6219c05580c308960abc0128faf1e7603042b7836b1f1a3df4203808506920ff400d84851dfa37dc68f812705520f6c2c5818d1bfe047c0d58121031e03841628f13048a01dc0b2820b06ae085c783821304560fbc0a240e79e2606141078115053503867c68f7d01ea0472061cb6b16d216b420340c1967a2d9a055c42b00b5022e5b5857f01160e941988290813f2dac19a808b074a0a42049c8670eb60df2020c4e70296010415682ff02ea0732042c2af07ae10345b785ad0302027c06080c303f20532026c03308b62da41578be7080a2db413a804d01220f0a018cb6d16d600c413a83e303620cb203fc08506c205aa02ccde300fd01365b68b6309ce052c2b78b6904ea07d4088828300b21504026824b043e07340428175078600ec176407f8406046203bc38d0706077202ccb6d01660b0c5b4813b016601640b24075888e012e5b68149049607da002cb65000a02ac5b785ad009611645b6842f0ade1634152404b800a02ac5b785ad009601dc5b3807516c901de00280ab0b562dba025cb6d16ca00140558b6f02d22d8c273814b16ce1a2444082c104923aac68581371bc6002c05d815d064604947108483042a3b0421b82431f1a16b42b78f7d0e6e01dc5b2800501562dbc0b48b6d16c6139c0a58b670d1215bc0708271009501de7d7841108b22ac43b380770fae1f6407381cd053a3c4c05881ad005e07a479d82ef08e6028c1638113012607f2025cbf116ce16b45b6856f009501de5b385ad16522d940868b63022e2dac08d8b6d09ce052c43d87370ade104422c8ab10ece09343eb829d00fe01dc0e6802f03d216ac0f083b304e2107413c411796da052c5b3856f16ca044422289f505de1044558807e821b2d9c43d85ad0e9e219c1d380ef0fae0432080ceab1efa0ba40998f131d823aac21b8f8d1efa2db47598357022e0a047838f9d1f3e04c478d8a5f0962062c01b40ab873e2d92005c0bb0015012e268876708b2073402540a18482219c0cc4083863a054a029c3e3036100267ce81a308aa014a002c009000a2d940968b6c800b0024002808316cd012e5b68b630296012a041cb6516da2dbc21a8ab10ece15bc17a81010856087459583a714ee020a004c39f16c900165b38179058200145b783fd07c90016050800516d6046c5b28b6d02f204b400440a196ca0b040028b6b02362db40bc812d16ca21ec3b382af16da027c5b28ab116de2db421581fb03f20edc0d680b70299027e5b781870692030c060839480132d94558887b0ece1cdc14e8b29049a19c405086890012107c01a81ad03e2027c055882110520fd45bd8b3706f105e61cf8b64818f031c050415380820c5a096cb6f0ade10bc5b3828908b20d02049cb6d0afe052c2738275050612c41f182e704a6022c139406b96da15fc18240058582378c685815d1bd6369c5b28df71bfe2ac439b812d02a609543a98b671c4221ec433829b06ca024c1a2829d1c1638341b883df000a03fc02e87b70f6a20b46c9878316ce101c344813b00822dac077819700d62cdc0de41539a163884089412d9c420b0468581371bc602ec0ae80c904fa0c8c241844f1d8204b418882f316da2dbc2b78349053e3e347d783571e763c4c203811c822b067408a8b6a81eb0b2c5b58efd02f6378c1a7835f022a03d208ecf7d16da2dac77e82c51e0e0b3c78d813305ca04c40bc844906fe0bec7938f29069e08444d981530239044e6f1815d1bd6369c5b28b631b2a03fc08943118492090a179c39f16c909f65b28b670ece0d6208ac2f307be0e6203ac0750229046613e811885f30b1410742f78fb2072a160cb6516ce22045b486130ece0c420d8cb6b067e06c2089cdf71bfe0a6c089836482bb04dc0ae4159886614240ac82c107950516098844905c20dfc0998f8105f63e447d4814483fb3bf408b41e780a2083a08bceab085a045a0bdc2df02f506160968eb305d23b24099847505ee0a0419c417b82660b1417b8343067105e67be817a82bf07f41c782f8806f3df401b8b6c826b2db4273815e822f0d5c08b40378736079c09a818502f200da0a9c185071e0e8208bcf07022d05161088152822f0b3c78d813305ca051206dc0db06d2045a17cc2f7060e0be20a2c2f7026205120bdcf8102f5083e16f83430266083a0a9c3bb0239053e0a7815286730844098833902390eee09a818485f308441a182f9006d0ce619c818485f310c40c2417b9efa2db41cd81e7026a061408e817982f20bec17c817b1f190e76755821485f30e7417c439b873a3e5a172cf211e690b3e78f82e48017002c16742119fba08420c2cfdd030906a61cd81a8877306b42054167801a059a10cc21916d5099e43f8266853f0a7c5b7428d851a2d9a00dc01b16d107de0fb8b6c873f0eec5b3429591b60a5215ec107057901ce3b8869511b601ca130c87d0d1209821a5c3cf0696236c0d6429796d22abc2048465052d045e08b847687032ac43b38a8c862f139c20a42ed96c6139c176831684c3181c36e826083df0e7c37881ee862f10fc05942819e260a02154c3e90b460f6a140c2a90502) (q (ReplayFast.packedGroup 6 0x65c45d842700420b1a013c2f51f5e3cec2428b6f0ade0eac1a38393004e06041b98f2705f101ae77e8b6f0b163cec7be8de306ce08d419280cd055e3afc1ce818d1c420d94162811d041e034c1fb81fe8043295c010405396de12142c5856f075610f414c8b63047e139c0a582cd072a0dbc0e9803b064a075c134400396da121c273814b0ade09d41f1805304fe0aec04081a100fe02d410f800306d9012e5b68b6b006e0dbc029402396de2d9c43e868916c62db44e3867104c2008c0168073009627d421e842f0656306403b404b96de2d8c5b38689004601f45f38b6d00d615bc0888b6b02c6012a03ecb6f069219c44e3887d00e600b41308b6d16de15bc12781dd04ee27d421e8b2b00ef01dc33889c7037e040c0a7407796d600dc210804e80d719c44e383f30dbe21f43448b6f0b5a2cdc59d8349083e2dbc2b7824f03ba09dc4fa8b2b02062abc45f8095035e0b1a011cb6f16c600645b6814b0ade00cc01185ad0b562f9c020806b085e0dec06280a5012202ba03ac2cd01bd01be5b68b6309ce052c0ea819508d609fc16a82e307b100be5b6814b0ade00bc03a833680d72abc45f8b6316ce00cc027801916da139c0a5811b009627d421e832d037e0b1c12b807d03962a1420b80e303aa0bf41c5404b82362ca455788bf16da2d8c0a5856f066e0414138838b04a2038c3478041039a012c123404f96da139c5b5803704ea05aa011cb6d16de0d240114031806210ac5b388670d12016a026cb670d12024a018cb6d00122dbc2b78031085e1634152403180122dbc5b380310b5a024c344403180122dbc5b68b670eb615bc003803116ce001c0048b6f16da15bc59d834905ea12141e3802301e621f4344875b10ce2abc02d87d7006a1f640e588bb054e0092018c68910fa03cc1de834911b20b62012c3ff058e02743ff809508ba295c213402396de15bc127843d08761232010c1cf14b20132004c009000a00945b6802316c6139c0a58b67167a00c43ed87710ede0ddc07c82590666008422b402396ce2cf412e400996d62db4003802500d62d8c13a808b00122d9c344804e80132db413a84d700460022027cb3d13de1d6c0dd828d07f100960128007000a2db40bf806f13de2abc03b814b09ce2d9c12e80310d120fc402087710ede038c159856f0106013c45d802f04fe11ac163407780de09745b1406f967a2d9a02acb6d0afe09d41f18283096215fc240846a80a72db42bf827507c60cc414183db034210e2027c377052602c2012c025167a2d9a012cb6d16d615fc002821916ce09743448b6302960744012404d86c6073a01bcb6b04ea014a016c68910fa01ba00bcaaf139a099a003c00516da2da4003801716de15bc2178b670d1200dc0a5823f03ee126424d804d020e169c0418093008204d40f1802d005e08e4197831905a208ca026cb6d16de15bc217814b03ee031400c84e716d202ac13b82a306aa055423c82cd00aa059c1e4804c806f001c00b8b6716da1a245b7842f0ade2d8c1448092803f2dbc5b6842f0ade058c5f383aa802f005c0028007003e2d9c01b83f0809b2da4157850916da097c0ac8055064e04e201bcb6d16ce2cf4273814b085e042c010cb6d0ade139c0a580830109007e5b18b67167a097200bc00716d601ac5b1801716ce219c3ad8689006e0df200bc007000a2da400b8b6b00d62d8c5b68275055e0f8c00f81db02ee21f45b3401f96c62d9c010801e806f001c5b3810702fa1a24215805a806321f4110401f8eb62cf4284804f01d60e7c0ad4017803e2dbc5b58b6d04ea15fc04f800716da2dac2bf801f16de10bc1bd8b690392005c059401f800e2dac5b3806b02522d8a004cb6d09ae0a12003c00716de27bc00f8b6703ca001400d800716de2d9c344801f16da00240a58b6b04ea022c164802596ce0cec15987db10fa0c040cd401f800e2dbc59e8b6680132d8c0038b6f02522d9a003cb6904923b0468581371bc602ec0188d950212388406482db0646120c755843704860014004801f01062db45b38689008203dc7d78deb004a139c0a5856f0036104c04280071e76013411f82af16da139c2b78275080e0f8c15b807f05e2169c01b404d9dfa040414d8df71bfd00de114821e800f00145b6856f0012007c0a584e70106006c0428b670d1200c402084131c4200941b58d0b00ee091459486711e7600dc1228b6d0082104c0e687671b5237dc0034037888208c42448df70e6e36a4003cf7d16d2092476081371bc602ec6ca810901920b6c19184831d5610dc1218deb06a203fc1b2835705ae0b840998b6d01ee3ebc237821704263c241158131006e3e041bf823b000e3bf40268d1e810b2d9c43e868903661f6c1598313005e0122041cb6710fa1a245b684e70856116c02d83010076064a018c00916ce1a240494025800a002400f8b6b16d20cd40128b670d12024a012cb6b16da139c2b782af07c600c410c808302e200ec0a3401f96c62d9c3448093001300145b485ad16ce030c0558b6d047e139c0a582af004a3ebc79d8b3b166e1a2471080c10ade09241b58f8d1d823df468581371bc602ec2038187010a0d241fe8efd1a3e0f6c06d8df707c20d746f58323019237fc24182db031a3aac21b83070756121403b858b01ce07bc004808f004e007c1df40ab88b600ec055407796d2) (ReplayFast.packedGroup 6 0x5c1f58017034e08f40438043075209ac0a58321043610ac072887d057e219c01c4011885200aa002c35b17ce035a000c02b000210a45b3400180022da400b82af000a0e241ad400596ce1d9c43d800116d2005c002869501de090439b8ab10c161ebc0cf842b00ca018c11b8019016e0abc1f5803100920ff41ed8011016e2da400b82af13ea014c5b68529029a000c007801a80230e0420d877d16c60054021847b002202bc1368057003d001600280330162005c0008b6907d62d9c3b38ab1035a2a140518035017e0b4c018873707fe009a00ac3eb0016169c01282af16c60aac021813f007a05bc1758191008a00540f98318806b0abc0768be707a100ce5b3876700da11b2018c00116d2005c1f580bd06aa0f42002c00116d22d9c3b38b670fb201a4033801707ba0e24157835a80032db400b800116ce1d9c1ba83588003005c00083eb0692001415e8a7516da0e241a48017002600c418f80fd001100c6228856f16ce0e24028843b006500160258b6680032d9c0278b6d0712001400089f1117600ca002cb67009e0e243b38b6d10f61cdc5588017000a2a2c4fa80350c2215bc0188349005e00dc028801303f62cac04c83fb04de22d4054813c8067005c1a48451002600cc0fd801c806b2ac45b38767000a2a2c01a81ad06922ac45b38767151627d4027838910f61cdc0168b2b100e02240d2400596ce1d9c43d8737156200145b3876710f61cdc558806300c218443d787810629001601a86130f5e1df43bc810f0d260012015c017005602345b6402b86622daa013cb6d0ade0cb40154023802e02f403c400d802e16ac15c83eb001a0d2411383d3017e071c016802707620e141038b6c8033019403080188007008c001405383120f12028c425084500261a98008802710f400983028097013c46c88db0eb6058455c8613081e012c1d1404f95721d6c5448409009e2ae44f88408809f184c55c875b00960894116837d01361e3c13d404b90f61a5420780350e62096c3be87ae80930d241a681ed16cd009e0098026808f004c1d7404580260c6a020c013072900ee0098468806f004c0b6403380260a82018c01307cd00be0098340805b004c074402b80260a92014c013049d009e5b785ab05ea2db200dcb69003600fa012c5a301a9004e00b8b6700261a245b68b3d06760dd2009cb6716ca21ec3ed86890049003600b800d002602f40ab402396da008c0a481f6804b2d9c59e80d88047011c0e14003834e000a010cb6903960a5a00fc1b70372097a00ccb651562031a00bc1a70005002e1a4800a802b06d45b2401183b20702005c2af050d0026008801508c5001e1da834a800b00d41dc400396da00140048b6f00622d8c273801916ce1a24001842b03f6116c166803b0326016a001c005000e00245b7803116ce1a245b18b6d10fa007c55780170082000c005802702ea342c09b8de3017600c46ca810906460014003800916de000c7108483019237ac5b1835116ce1a2443e8023003e0d2400b85a716da0104005853500422db421e89f5155e2d8c11f80190066100412b832d014e02e404b8391072e03f419e82c700de105c18087d7039500860938365056200b468f8aaf0b56008479d843d13ea3ebc7c68f13047e0dac273814b0ade3df43b887671b5208340978eb505160b740128b6f0b563ebc2d38b6d16c6010400f8aaf1f1a3c4c11f8b6709ce052c2b78f7d00760bfc134830f03d600d416f88d9117604cc16380551dfa057c0f1802903520e5c02e83cd02cd009619680b901c622ec16380551dfa0f541678133004a057c1af81eb00a2065436e80450092065a013c5ab015a0ecc3eb82f6804b00ac0f180290759002e557887d0d122dbc00c8b6d029615bc15281f7005e2cac0e6830f0ee200d44f888bb010206841ff82c7039e1ce43ff846b0616117401980a68007005c0028007001200c45b78b6706922d8c00c8b6d0ade014c05c80251a1604dc6f180bb006236540848323001637ac0028b6306a200245b7801916da001c011856f075610f45b38689003e2abc00b82f5069212142c5802102e6049c02c80fb10fa0f1c01680031dfa347c02980b91e7637dc7d780411f1a3c4c1b58f7d0ece038c6d480f111760ac41ff818d004e0c3c71087ff0412117475a86dd07aa063c0f3402585b2236c46c847e80432d8c11f801916da139c01b804f025601d200bc007000a00245b7803116ce1a24011801f002e2abc7c683491e2621f45b1823f06d6342c09b8de30176365408483231bd600645b684e706a2052c2b78f7d001616b46118b3705ea0eac14c8485090e0f1c79d8faf087a37dc2c581731bfe347c01681270232047c07d804b00063bf40298021177638841b282b1031a009c11c8025065201ac14a82011d560614216820f1d7e071402884f70342077a012c017155e3e345b7834910fa08fc344823907da01ac01a80d111760092010c00700122dbc0188b63000a2d9c344887d0046007c1a48aaf0b5a2db42b783c700320eac21e8173005a052c27384870096000c68581371bc602ec6ca81090646002c09383511bd637dc6ff811901f60dac68f811f090a162c17a8faf05322cdc61180171f1a3c4c11f81d300d6075c010819511b601c2010c017155e21f43448b6300be03440eb822f032a02841f68045006a))) (q (ReplayFast.packedGroup 3 0x240768389015a050434a8693035a0084003820502a20992009c349002e2db400a843d08760c7c009800d0002005c5b68b6506ea0e240264013808e06041c38012802b0034000801716da2d941ba802f07120132007cb6d002a2d8c00b8011034e006c15782bb056a2da41d8834900f600ec1b78019001d006e00d8011002e0fac00e834907a5007600a8b630712013200dc87d002e00545b1875b01ba02fc05e80490012010443381228013005c05e8011017e0cb4024887d08560ec41868009044e0e1401640138ade008c01480130876007200cc38900221d6c12081cd02821a4c34a87d7051d00560088b6d0ade) (q (ReplayFast.packedGroup 2 0x50c18f4005802e0004157800480032db45b3801707d60ea41a48013000207ec0fc818306de00241ec400196ce005c5b6800d075200045b2837507d62da4009842b03f607e4003836f11760024076838902820f744f982650f0e0812003cb6710fa005c00683a900022d941ba83eb16d210ac0fd81f906de) (ReplayFast.packedGroup 1 0x5b38011000a000400b83eb001600345b38017017e02f45b6832d034e15bc1d48001055e0fac007838917ce0b4c001813b007e0c2413180cf0196)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400100000800000a000000000000000088020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400100000800000a000000000000000088020000460000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400100000800000a000000000000000088020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 87, 91, 157, 159, 183, 204, 218, 228, 231, 235] 0x8900400100000800000a000000000000000088020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
