import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1b21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1742a845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d2394718c5)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x107145) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e31c61847)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc29833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe616c29813) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12b826))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc2a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642a819) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc568a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1742c855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19626c45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1a233c668cb)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc21642a849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1aa15422815) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xe615c29843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744a81d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19631461883)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1642b853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1aa1642a845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62cc51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842e859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac678cb)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d895) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0x1aa1742a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xc21742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39833) (leaf 0x134838))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1742a853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0xb615c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc778df)) (.fork (leaf 0x13a2544681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1642a845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1be17c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac668cb)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615429843) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x20220430841) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x12e25449883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da394668c5)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x1ba2744681d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2540e815)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1d1)) (.fork (leaf 0x1d21e434867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2b44688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d459893)) (.fork (leaf 0xae15429813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10f1bd)) (.fork (leaf 0xf21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0xba15422815) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043f861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xea1742a853) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10d1df)) (.fork (leaf 0xfe1ec3983b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xa213c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac578ab)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106605408))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c45682d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1742c855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca33462845)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc598a3)) (.fork (leaf 0xb615429813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43b839) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c31843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21842c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xba1542681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x6604c)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba354668c5)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe615c29813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a631461883)) (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c437869) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xd618c2582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1642a815) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13a2344580d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021842e851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1b235c6a8d3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc59893)) (.fork (leaf 0xb615429843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b819) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12222408809)) (.fork (leaf 0x1ca29451825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea15429845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43584d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1a616c2b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0x10815d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215422815) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x1d21c434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1742d855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be36c678cb)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe615429813) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1642a845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742d855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe616c29843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c31847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc217c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1642a815) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2022043f87d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1101d1)) (.fork (leaf 0x1d21a433849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c567442985c208a41684427843a0b52212c2d517220b3a211c87310f22cf2210c7251649105e281840f8bf21732206ca17143a2cf2202c99f0809102e4fc89f11679102620f842104e5101e1e08977080b268c1574403965217e4054827488031b4c3678b25021a0ffe09c813b05250ff65c9881287eb17ec2e643f18b9a0f3e20d841904e50f26594827f16f609ea1e3c189104202a4303827487832cb44b9825512ed0efe3ac8b290bf22cba1ddc4e909ea0ee64a089e887570f7c1f2829287533f447f04337866e38a21d2c3371c4d0e8e19b8e24873f0cdc711439d866e3882181c3031a750e5e1818d38872b0c0c69b4393860634d21c8c3031a650c4e1898d2c871f0c4c695438d862634a21c5c3131a4d0e1e1898d24862b0c546874381862a34321bdc3151a150de618a8d0886d70c546834369801633fa1b3c329195d0d961948cac86c70ca46554361865232a21afc19b19190c8e1918c7c86bb0c8c63d4325864a31ba195c32518d90c5e62f832b062e31421adc32b18990d665fb89e8868b02bc276812a86831f3c5e587cc867f1054139433d8b020cee1aa83d086730acc362894f0d750cde70e80011c3d0cd602a83d9007204ba197c12b005604c2193ca3914760a32190cb270f422f143cf431d990a321c18cc6d116590c5668182bb1a090c4e6908d2303131d6c5948189165d0c2e6888b751a2506be69e8d3f035e1ddc59343039a5e0b8c698419d99e233bc6648b711995002e0058cdf19d9002e197819d065232c418d8ca3064e324c1918c8306260c2c18a8319063a0c0c0058fdf1fba304a005c00b18410c0e1818c2e863b0c7461c43198632311a18ac31518ad0c2e1858c6686270c8463a419d86520c6c0cd8323064a33146638cb3196a32bc64f8ca1192a323c63e8c6f066a0c5c1898c4f18a2312c61f819d18790cd662f811f18b10cbe194831b0336336c66e8cc919960cb46608caf194232346428b5d190d0cb66658cc919662dac65a432b865630ec1588c3c86570c4c61f4329994a0af4653431b83360c9c648419b86520cac18d8317062631846318c5b189e31446258c3f033630f2195c32518e10ca61918c7e864f0c9c192832118e50c9e1918c80864b31a40018c6a864731dc1598c7886430c2c18d8c6486170c541858c54862b0c6418a8c4486330c7418c8c36863b0c741908fdd1fb63042190c00b183d0c761818c2c86370c2c18b8c5286170c541858c42862b0c6418a8c3486330c6418d8fdb1fb2303a18dc00b18390c661818c2a862f0c2c1898c4086170c541858c32862b0c5418b8fd91fae303218bc00b18350c561818c2886270c2c6188313062a3f547e98c08862b002c60b431386063092185c30b06263f5c7ea8c0a8627002c60c430b984e0c0e5908c2280172c7460a400980122f0c00542fd80122f0400542ef80122efc00542ed80122ef400542e980122ed4005400780122e640054005800a2d3400342e3800a2d2c00342bd800a2d240034003800a2d1c003400180022d1400142bb80022d0c00142b380022d0400142b180022cfc00142af96462c7c59c429396422c7459b428d963e2c8c59a4273963a2c84599426f962e002a136cb13001509ae515800a84d323440034265919a001a12bc8cb000d0956464800684a7226400142518ece001a126c765000d09263b08006848f1d7c00342458eba001a121c6ed000d08e63758006845f1ba400342098dce001a102c6e5000d07f6371800683f71b8400341f78dbe001a0f8c6dd000d07be35c800283d71ad400141dd8d66000a0edc6af00050766356800283a71a9400341d18d42001a0e6c69f000d072634e800683771a6c00341a98ce2000a0d2c66b0005067633480028337199c0014199800e19940024197800e198c0024195800e19840024193800e19740024191800e196c002418f80061964000418d80061954000418b80061944000417d8006193c000417b80121934005416b8012192c00541698012192400541678012191c00541658012191400541638012190c005416180121904005415f801218fc005415d8c6a00220a2c6310011050e30880088253183c00441258b3e0022091c59d0011047627e8008823713ec004411989f2002208bc36b000904561b4800481ff0d9c00240f986ca001207bc363000903761b0800481b30d7c00240c586ba0012061c359000903061958000817f0c9c00040bd864a000205dc321000102e618d8008816f0c6400440b5862e0022059c19d000902760cd8004813706640024097832e001204ac1950009024e0c98004811f0644002408d831e0012041c18d000902060b5800080ff059c000407d82c6000203dc15d000101e6062800480eb030c002407381820012038c0bf000901be05e800480db02ec002406b81720012034c0b70009019e05a800480cb02cc002406381060002029c0810001014603e8000809f01d4002403980e6001201bc071000900ce0378004806301ac002402f80d20012016c067000900ae03280048053018c002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cc2322c6fb0ffa0ce2321c06700ea119a2eac46d16c6119a0f2c2cd17020b420f1cb2703c62dcc0f245d1966217545d885d08baf2cc42eb8b910ba1117622e8132818f0af406346418baa2cc22e6c5cd166118fe2eb8b308a4b14945974633904e2ca217ec2fd0c6504260848b248c7b1c84592463b8e462c9231cc979165918de4ba8b2c86630004198463592ee2cb2280c2bb02d90ba617485008c630acc042410382062c92086c10d164904160828b24820f041c592410b82162c921d7c3af1655189e1588034875b0eb4595436d800a0db2312c52f165d14b62968b2e8a5714ac59741e983d22c9a310c1e3164d01de001807683bf077c59341e783ce2c9a30fc2bb0e7509e613c8b2884f709ec594427784ee2ca218fc007063d09f613e8b28876f0edc59543b5876a2caa1d8c3b1165518763cf8b268c371e8459346158f362c9a309c2fd162118465698b308c1f002458c460d959a2cc2305cad51661181e5688b308c032b3c59845cf8b9e2cc2299c2b30d750dee004863c86c714cc29c8b3a80972c9c3ba8a9f0f3d0126025804916561a2c593432586f60d8c67c819d19f6337c6718ccf064a32cc0748cb486c7337c1b145ff843a17f618282d683c30784593438393f61bdc1ac430b87060e2413940e5965e180c59781870615038607280e104e517d66b887d91ae517be4da89bd1679179e5448bf48b0f161c62e436386c6339a2b4c5691f4917962b48fa2863b0c74644455f8abe32622f1cb2b008a013c1d845e19efe3e042c88b2e8bbb16342be8b3a87cf3a4c1f38e948ba7371441d8dc68b773b944d28ee684a7094c25745b996560ebc06e83b08b531f9c10c82af000a0a4a2d3ce03061e38022d2cdd31baa37146e38db9172a36c21d9c3b31655168e592810516ce040a2c2c585165d16861aa852e8b3f061c296459d9656166e1db8b510765166620485d88b2f2a642a54595830a222c594459386e213a427f45899342267459e4529928a2524207c40f166113ee36786d308972c940868b5102110fde3bd878105190da617382cc86cb0b9c166835f848208fc139432d88962cc2194cb2702ee0bc40f0431b934a2cb218ac78f0f220a32189c529165d0c2e2c784fa86071e2c3c2828c82ef05dc3a88b268337253c4a5828c822304bc5b1813481df3a4c1fb8e9480170c2c2c4830306260c8c68f831506ca0d7c005819b06360ca467f8d01065a044465a8cb319e233bc6428c8701de1c045924111991a32841b48cb319de044464a4369995e32746568cc319ae337c674435f86be32f41b4819d19a50d961b4819d06ca335c675800b1a0116260d78d48861735746ad85891a960c2c6a645898646346c1c78397070306bc6a34323870216241b18ceb06460d9466c458999fa0d8c66f8ce686c70c8c66a8cd3065a0c9618b8cb886470c5c1af8cbe862f0d8c2c4859306460c942c383168b270c7464545898abe326a2c3cc5900c2316a2c1ce0f000e38422bfce4d000a393a2bdce5b11e515e678b84f11e2915b62b68f77154e3dd22b6cb2b0ada3dd45548f768adb2c9c7ba85771eed15a67d084e71f3d158e7e082fd1f850d9e7e480091f950d961af8cc306ce157c18d8c9e86bf0d942b1831d06bd158e2af8c9c863b321418e8b250132321a1abce41165e0d5c71f456181222cb44fd8b2484eb09d459442a59b8a0a946e3455f992a02c464b455d99de33c4396872b055d156e7468ea11d262ea474a42e59bde0b946f84559869e0e0c1984557915e25ea2a6c67f0f45152e5448bf88a6f3d6429b8f5a8a9329745f78a5e8a8f25c4596454584362cea123c7c5048e1f22298cb290c0612ac59484a9014e0a4a255cb2902fe12aa208c21903bd0cfe208833e84ff09fc594452780ca01a412e45238ba62cc227fc3ab052613f602a843a818b118c0628468877f06241df8b2f09f70d5429244f9945e28c414644f78f3a2c9a27ac4ed09df016c1e844e795ca178c59844e3843e088413944d98ace15ac59d44d790ca218c4348b25164e011c08344d58e4e2c92268c285099f05d413144cd8212043c4358047164d132e0c282748993088404244c581a6035c13944c38a26144413944c187ae2d5c1ed44bf926624e415744b995c212ba25bc005028604a41b644b5965a25dc5f7897889670eac1d844af92e62cb2255c28504f912a613a827b011a128e143829289431014232849f937612764e082ae89370eac1ec449784ba2d6413044958612068421244938f2a07945bf81de89230d34240846489171604245448f9aee3632246cdc50516371a245c35507b912264bd8b2c88f31de423bc7430e750bb67c482ed1f1511d65c782cc88e70c1409a4471855e22ac4bd445f912604ba22ecb61025d116e75b8ecc88af3c841748f22889b3eac2264455861204ba229c5030b9911464178b28889f162c1ea42ef85de3ed2226c2ef1f65112e2eb8b8d0b990956104825484cb1dfc5444255855e2cac12a82651201112637b89e884ab082412a42ef9f5e0bbc7d844479022203c1464445901a202c14644438efe2a22220caf315f22cf212ac255055d10fe4588ae114b1101e2038b2c887b259440686f10d7510ee1ec8b9f07a910e618482d4886f1744598443586ea0dbc13944338da62cb2218cb2915fa2092217c1870a4910b659888010857) (ReplayFast.packedGroup 6 0x31a3afcd710fbe35ca175ca2d152e1d3421f42dd85d60b7459d475d87fe041a39ec73d0c3d1d6e362828c886710cc36781048ea30ffc09b47478c3e0a3239dcedd1de11ce64c18634810f021c31847379c561c7c71647358c2a074430d404b80962f5c27b47339e823d447b04731955e183a24ac2e709291cbe41b82ae8e531dbc3b9828c8e4f368c6dc425194b2094453042cb85962dfc1684471965a101c20286cd08e11c9659688b115e212ba391c7750f1a0da4593472190d61c2238fc8b516591c76595856f008e0eba38dc27916ee09ea38bc5f70c0a1832388c8630e131dc442d415b966217ec196415982b6056459d470595c22cc427382230a451c0e3c387830519143e51e8b310a1e2cba20aca2d065a17dc59740d5882a0354264470196520a1c05382788dc7038437146c7965a22c4363425794be095c52c46ff90c61dfc42d45098a12140c57186008ddb0c6459246eb808a078a374c35306611b9e286850b04e51b96101820705251b8e27284ac8dc323ec47e8a58899302b404584c88b2f1dfc2cb46df964e0bc40b981e08dbb2cc45708a2d0c011b6601e81bd0c4d1b4e51a8a3705191b464fe8b2c8d933bcc76c8ebb1d891b1e59689f7095d0e365978603030a14921b0c6670d0e374433683371bc60d842bd868f1b7a0e3473a866f0d2e374c2c18e9f0cf2116c6f38eb31d8e0de41c98e771d163a8475a8ec90d3e3b7c3528ef10d4e3c0435583a30d663cd41778f41071e3d441b38f61089a15e433846bd9e763d3a35dcf3b1e950e7e7988f0d073d1ae67748efa87170e2c76d46b79d823b6a35acec11da919e674c8eae8cdf39bc74145839cde3a221c6c583071915ee2c1857a8cdb372c6ef466b9b963792334c5691b69199e6cf8db48ccb367c6dd439187223632331cd771b2506be0d78d688cc335446b4465f835e358a32ecd511ac5196e1ce866f1dd50e761c5866d1dad0e2e1c5866b1d850e2e1ae86691d610d761ab86671d350d5e1ab86651d090d5e1ab835d07160e74719435786ae39c21aec65906ba198c6fb46598b5219846f045a98ada197c6e6456d8ad219746db45698ad2196c6d04569872219646c74391870e0e446bc4387835e0e1c6b241af86d606bc6a94035801e0034158805b086a00d22b1c7df042216a223cc2bb146e203c23c4317862e19e2195c31719c60cac2b68cf686d70c5c1b5856319c90bb617685688b0f161c2b4467385da19ca359c5870ce51ac67ab8f668d5f3d547b346ad9eae3d92355cf551ec91aa679b8f468d4f3cdc7a246a59e0a0e92351cee31ded1a867708ef68d3f3b8c77a469d9dc23bd234dceb71d9d1a6675c8ece8d2f3a3c75246959d223a92348ce911d4d1a3e1ca8e7a866f37ac19b468d9bda0cda345cdc31bad1a1e6e08dd68d0b370c6ec46819b2e36aa33ecd991b59002e0058d848cf7002c6c1467999c60daa18bc679062e32ea33cccb719a10d9e7dc8366872f3edc1b3438f9f723ef21c0cfb71f790c8e1918d6c86b70c8c6b5400b8646002c6b7432586b63552191c67907020e5c1c783250646347233cc35b1ab119d61ad8d5686cf3eec1b342ef9f5a0bba2b4cf9d0ad119ce7cd85688bcb3e642f246719f2e1792176cf7305d9161e7b882ec8af33db42c3455f9ed6157a1d2cf1307490e8e78883a288af3c3c22b85791e35115e22b8f268cdf3b4c336cebf0cd73ab4334ce970ccf3a04332c3571cd90e5671d8394872738e41c9438d9c6e0e322bfce35071915ee718838a86af0e742bd857f1c5e0d5c721457f8afe39422bdc57b1cbd0cde6ff833686f337f41bc43619bf60d822d3cdf906c1160e6fa835c873b198c1ce85831be6169c70245838b06384a331cddd0cc3372432fcdb30cbb367432dcd8b0cb335d41c8cd61070f06bc6a7436b99ea0caa0d7c56d035e0e441c38d1519e60daa0d7c1af1a8115b66708563996e333218ecc4b06390ea6624831c86cf0ea41b385631f8d0d9e1b38fce87530ea42b685631f8915b61b38fcc85db0bb47c3856d1ef90bb61768f908b0f161c7c2856d1ef5161e1768f8e8abf157c7c1856d1ef1157e1768f8c874b0e942bc8f1e874b115c79543a3874615e478e43a388ae3ca21cfc39f0af23c621cfc4571e490e561ca839f06ae392a1cfc57f1cb10e562bd8e6687270e4c1ca83571c910e562bf8e56872715ec732438d871a0e4c1ab8e46872715fc72a438d8af6398a1c5c38b071a0d5c722438d8afe394a1c5c57b1cc10cde19b838b0b4e38321c5c5831c350de61d283790b4e382a1bcc5831c310d861d183610b4e38221b0c5831c2d0d761cf835d0b4e381a1aec5831c290d6e1ad8395064a34641c6435b835e3512195c32b07260e2c1bc8d16865706bc6a1431d86c2157c18e835d06560d6c2c346578d0e012459245098a122cba32aca370e8a200430f44a99e163c244fe8b2c838b071459581c7013612ca1f8c4a91651060659885f707e105b615d81b5030205b2329c2b30d7e1aea328c2b30d8e1aea2abcb2d1366155a042c2b3011602122d0cb2f0bee1682327c5911511156600085588a9b2c9c3ea854c8c9b0acc06480a90109192e5938a990ea21e82208cb27008a1042297cb2f15660d542974477857611da324c2b3015a0212264c2b3099110f6159843c883b2cc420e83f48c8f0b842134417882e))) (q (ReplayFast.packedGroup 6 0x2d5c09848f59dda1adc75d48ed9d262ea474a46b98d720e7a230c4611da123ae4a88b2c91cf2cc42e78baf0c81197e59381e916a6079a068c0d10df232d466f819c81a32c9466580d1196a197a472c30502611b0637886c10fee2322471c1a7035609ca470c74f1532296246ecb2d12a20e0a46dc25b00de098246ccb291b5e174c46bcdb91b9d234e5928ccb0cbd1cce3478de70d2e0de422d83930d3a39dc1d48e8b0d4e3a843558eb50d663b241778edd0f863bc42268f010ce20e8c2bc88330e65156e2ad87da8f432b9c3d048d18f422cb23b0c3ff0ec1128e14284a289b31fb426c452d964a011c178810281b3149406c852c8eaf1f443ab87cc919f2ab45578588919b2cc42fc82230ba110c659486db101a10c2465c95712b60a32464c95b0db614ca45fc1c1001a0dfc01e88be918f04f409f836307fd16966ea85a51b5e36e2462c3730679230e1eb8b9d07a9230628286e8917f09cc262862686570cac3b182ae917b14f459d44cb9652180c26548bb81be22ea10bc213042e2cea45dc0ab0c6122e62638b3a8bc716e42f18292916f3c047a883a3116b20cc7a045d586aa1752080c10101fa096a26cc56709b2211426384df05d122ce0c28776915b1b2c157453f8a7e2cba455c6fd0df60a32453c12b16ce04b2452c17714ad228e40488a195fa2b5a234c6c311520a32233c469173a119a227c05f089d1fae27887ea913f015422e489d87560eca376c8650d9e18f204cc0990dd9226e3d98003052513061ac84c09133296c5ec8a60912f000c2408292912b011c0f044b396560dcc259411982322cea0c1c1830a49224e021810a911f000c157488d965e05e4280859b812e0c4a07fc0f701fe166a444cae315ad09e6594827d16c209e2442c055025d220e0b982f104b50fce1f98b3a910323c4477844690e70c3c4458873165121ee021829290e702bc13a486f911609d2436c13d063d21a609780670255219e59580470ae60eba42fc139014a04c242ec10500da041a1facb31046e0fd210ccd711ae6084410c829290af13b442ac0af08c5214e33a83231b0235fc3dc8660812707840498620909f096c04a825e908f06241894845827a04fc59d417182e205e4280479f822e0a4a3cacb270e9e2a6430a46a5807e06ac0f0465f82820daa2f0c2e3055d161e596879f0c6d0e4618e8d5f164a1e54665865f091e1ee41c844a98bc2161a1d4c4a90d490e7e1d484a9073d157e2f0855e88af12a422b4675863a19d22bdc7370af515fe39b857e8b530c7402685a91bc90e4e39b83928d1f1cdc347435b863a0d6a192c31d064906be026831d035d0c8e18e832286af0c7439b804d06ad19a618e804d0cd115b618e804d0ad90e760268737063a0e721aec04d063a1cdc1ae8eae9087013418e865e8cb30c7402686589083013418e85a91bbd20f618e804d07210e1e18e804d070d0dae18e804d06d5067618e804d03390d861d487370bc212a41b04569863a01342b48dba8d03002c340467d801619f21c5c31d0e6e01341c546b38bc21aca176c5e105d919ce2f086728af317842bc46a987521aa2353c3a90d4d0e8e25483a2874b12a478383a490730ea4799483387523cd2379c6ef0de60a32020cb25027601040864831830a14021a9c3050c8d06de1a98462836706cc0db8272905f0b4c5b782d4905b06fc0e08272905712346e94827951e2a5459e454d964e153433f87d5104d20a63f682e91675209e5ec84f68f4327ec3d04825861e222c59482230791120e6e282a31b8d11f623e84831675208e59583e500860ed21bec64f165d0dde1bb837d04e5208638b8603103f202459441e585c2079240ec1a706d1206e0bb874f04c520667b18f491e99205e7ac87b31eb5205618280cd05a1202e026831d070e17d424747ef945a182a3f6c3e107c62cea3f5c287050a13fc3f2c3ab06960f6a18cc8b5063212ba3f0c099095d042e592810716b2042a3eec091050e098a3edce7f1d423a8c3e3c3e71d0e39a473947c185de19c422687c28d131504597467b91522962005c31d0cf61a246af86570f82002a344c35b0015195e1058d4a87533cb42878f2e863b34440bb8d12809b013418e865707510136593804d063a1e5459286890751013659583a9009a0c723e1cfbf06cd1f0619283228f7f03340d587ae8f7b06b43ddc5810ac900ee59280d705ce00ec08247b98bea35323dbcb2f06aa1ed62c085248f5706ac3d547b394da29ac1574495819a12520a0ccf1028233ba3d8c35509c211b2025cb270faa1dd402547af80b61eaa3d6ca2d15ad1cd6593828d07ee1d0439a47ab8076189a3d4cb3115fa181a3d1cb2d116a1e8636784ae8f3f2f3c24440a186a20cc2043c0a1010d1e765708b2c8f371f443ab87ce8f331f443ab834087db0fb414947978fa20aba195cdc5107e371a18bc5f51af5067618b819d06551e561d4804906391e4674e87879ce63a1a3c1cd710fd635ca3becf5914da3d6a105cd71041635ca3bdcee5090e3b9a3bbcb2f06262e7c29647739e7a3d323b6cd710fce35ca3b5c6050bee181a3b4cdb90ecf366c6d141f183e211423b2c3f70e791d8e6e288411b8d127e772849f1dcd07c60fd81f10c69081612182050c6905560aa82928413122410484ae846b0d4c2924227846608d41394225844a089c13947618146) (q (ReplayFast.packedGroup 6 0x5d410881e6924f115c492ceed1dde16ec76886b492470b8426282cc92432c9c3e8874b0c35247e13088db01360eaa48ec94d1659246e4578586922b12ec59d491385c2036c1664911929a1a2a487cdc5053e371a486c8ef11e21112485c2cd16da0b4a345cae10fd51a1634586851b8a371c6de8db1172a36ba31dcae314b107f631d81fd0c792426170890784520b5a482c237102923362738ae1119920660088017067e0d3c27084628fd72cc43008be90c151aa646f88188d4f286c3f543a5874a1aa22d3c3a50d4d15fe2d3857e86b70d6c6bf483386463602354c8330d510e564198f4287270e4c39b83951cf921fe1c98e788ac30e4c73b40eb81d6158217cc591165d0bd617a8b2705f221fc592467789f219da2e0c0150b811056287841491bb104c46e47ef8fde2cc23d7c0cb0f5d1c8e59783550b22149236cc7890e450dfe1bf86d88b3f2cbc2fc859e81ff03fc59548bd9eb23d6c29b88bc8f57035c3d547798ff61d043bc861e8cc319d433048f58d861b6c21e436b8fee0daa1dcc3b91651214e47888ef0519048e0918b3a8a0f141428382728fb71ffc30047958dee1cf644588090e411be62818b2e87473c041d1442d966228ec216405d80ba189a34cc57505f9198e07386628cef0a3418187590fea1182331c0cd01d20c5c59245c18dce02822daca2d15c2182a2b0c0ed04e514b659386770f2911863a2861e88ab1fb41db43b9860a0f221d4caef0c250e2e3a9873c86d71b14464436189d212b218bc9fb0771042606f80e304e503ee0988b55026501be1d486a680db2ec4475810900da17044f484f10b5a016c07d406d80da2c9c0378173079d0b9646f8b2a855311941aa8b2e854f0e1c41e848f0416357a084c5c10b5a01bc0368b2716e623fc3688561021227ec59641098a5a2cac4fb8b2c80db008400f8bb111d601b41ac86d10ac22cb44fd8b2505c203341ff810881f703ec15482a710d103ee47f8065025a0ad409940759e721152036c62b1ed232d40a3806f090617045d888eb1d563be42e18f950b6a16b446f8b2b1cd624146ed836100ea01b4039806701f623fc77282df054e352c23083e71cfe0b946cd8d8706d6214c6ca8da70cea198418b8d911b4636fc2d28de706f20e4c73b8e8b1d421a0434583370d1e1a5c75a86991e723e9c66f805b00be202c6af86650bea373c2b68de30cda169c2bd857f0cde39cc33c8e871d3a3acc7658ec70d3e3b7c1d48ef10d4e3c041e783a300f620cc1408f411b5e149c1c5883888c32ec431588df16560f9c73f8e6b05ca17042d685b5120a376c6cd8d87196a051c1b0806d01f60dac4298d951b4e19d447f82df1a96198418b8d911b4636fc2d28de706f20e4c73b8e8b1d42120c340868b066e1a3c34b88eb1d563ad434c82e1164a0a9c15480751dca3da479c8fa71df2170c7ca8cdf10d2202c27884610cca27a434e8dcf13f60ea46f18ebd0df10d861b088f51cfe2ec431588df16560f9c73585c10b5a16d44828ddb05ca120c6c38d9b0d020d8406888531b2a369c34583370d1e1a5c15480711dca19d47b48f39196a051c03788eb1d563e9c77c85c31f2a009466f80cd00be33246af81af0bea210c6bd8663091e368c6df85a50cca379c6e783791bc60e4c2d38e770afe3a2c73987db1d0e3ad474e86991d663b2c34f83a90d4e0f3c0b98d4b0ada19b42bd866f0cf2115247ac5c10b5a0aa403282b5025a03342788907164911567638edf1de23c0447a43618b863e545d88ef90b82361c2da8fa711d63aac0378cb50c56237c2d689051bb6115415382e1164a242454c8f6909060af466f8b5700b6017c0988d5f00d6028c3ba8ee51b5e3d241b0490988aa0b8459282a7176223ac09784f113d227ec5964907976223ac4f489fb165911ce4fd89e888ab17042d6806508aa11cc6d744558b8216d42d6806500e23b945d8862b11be2cac48189051bb63da465a806f09060af44758eab1f4e361c77c85c31f2a115427889e913f62cb222accdf153211540998d5f00b61dd47a4836088e723945ab847286c32cac1f38e7f1cd60b946cd819d10a636546d386751ace17d46bd8d911b4636e43408f3902ee0f3c0b98d4b064219743ea848f102e0d8475d490585920ae415688ff00ca04d60988b5702690196032806904bd240e5928091089520e6776845790723bf422b48f5874620cc7a085271072115c47a8efc8df31a9c2d3857f1ce61be238dc02100322ca425180a30e3524065328f5a88ab017c22a407180e201e412f4829917220a247fc06d00e6097a47ec02100322ca418283f091f72c942108bc509a91e5e3ea879691f31dfc435876110b5206659588f30fda0eda3b0c807100a0a3207dccc9199601cc07d825e8df33ce473f87db07ce3a1c75a8e9d1d923acc76e8ec51de23b647808eed07463bf441984571e8220e429346b18042007c00c84a30ec1051e678814719dd149e79c8f3d1ea61ac435982ef0f86113433888190af101be37c84f10b8216b429388f900da01bc13082a9054e04c247cc5c10df213c42d6852704b6097403982a9054e04c247bcaeb0c251be637c8bb111d627a42b085c10b5a096c5d888eb13d20b8459289fb16591be62d685c10a4e1be42d685c10a4e01cc037825b05520a9c47b46f984c2125c12e8b2500da1be415388f7826a) (ReplayFast.packedGroup 6 0x222c42d454f915a12d22a1c5550aa2153c2a985430f762cba27bcb270faa19fc27b44219abe225a0e6c1cd08411e4673f8b2b1cd60f9c3c849f38f0a1d6423049eb966217dc374835f0b99277636d892c912f210c44b49c9880a1b2c25a47258d9e1c92499c96d04c5234e3bd829311a33b942408ee6845b08b40e84897891e1ee415347df9dca3b9c3bd8897093d182648d89728a0322a425744d58fbe1f9c157429f8c1217e430541d39b8a0a7c6e341d182e614020e4c413065906ee0e484d5037607443e441c98392074c3e4472f87821cba419c2bd055d1f0e16d82fb05a51cde45488d08c4f2cac01f8627078a0eca338c3cf0ab1048e338844c82370ebc1d9811b02451cce4f589dc8cb72724469439f93e61f0a18ec93313e61cca153c9eb13920a9a03ac9f300e9013649989c913d620cc1cf8737009a0c7432d8efa8a4f27cc2934391939227ac1c8480b93d627244054679926619e22d4c9c913d616a234dc9330d35116e499845a835f27240d74669939227ac334456d939227ac2b6439d926627ac4e488330739210e4e488428cb327244f58658908327244f58840907b27244f5883c870f27241c3419d93920672247c9eb091d15a64f589c90ad11a064f58680801727ac0058d971b590bbe4f982ee889b27cc2264a3592663aca519c9eb1b2928ae4f58d90941724cc75a472594161c92514c4e70bad289e1e2845c906b245422a472f906a1cba512c03f00690d7637b885a86af27ac49989c906ae19e44ff835c8f8327cc33987c0944712346d74a21964e05d432f809b04c1287e4bd82bd0f65286e4f98f390d6e3bcc1d188b5124e149a439c59510e52866598832d045a0f3a081c047020522960bb8a5b180a229250acdd11b36199a44aca97165624fc54c8895164d284e598894d0db918ee3a2863a94230a6c59d466b8cd615fa3edcb3115c61f6a506cba3075924f60c288310e4605cc49e8a8894132cac14983ab06660ed2503c11701660a4a501c4eb06f5025e04e809703d126b645889ac82df05e40b78500903f17dc301881f166128065448bf511d2126c59549ff91da39fa4f9cb2f1f4e18147d4467d93d6365433e483b9b7e1692151c1890c0a1dda14ac83b052a2ca214fc2a3053e0a4a4f7c5f7165d27b6596894113f618d24f5cd8704563622415cb291b6236f441549e7916a3d424f2c7751511278e336857a93c313c44f449df860a042416549dd939217d45938219028e0a9a4ebcd9b091a368c46b49d3860a039c16549cd9392337c0a083869397128c13f49af935e272665980e91969271e6d28db9113525c60578970938715847454547965a282c3678546937b02b423147fd8ff61ff414649bb87560a643f649b1965a151c5fe8636935f337c0ce49ad965a27dc24449ab869213ac1ed4469965a161c23484b4922718b44894183965e1b9c1aa81828f1f1e3c30f49a982ee2962018c03100720eca4d3c17f0501245625889148bc312044dd85e0887b02c4057843d165121563018854933f0d543018856933715fc6e78de29333172c2e182cc932f08a4316890a884f0b7c2134993964a042c08686d10fc12646593809302e200fc139482f860a087441747a18f422cb22bfc8330afd15ee419857a86f320cc1bc468d90661a3219bc833066d0d5e419835686bb20cc1ae44cb965a2b9c2574233899608cc59445e18bc20a4a49fcaa7127e2caa4c7cb2f06aa1684047852491cb08a4170890a914302bc4724733906636a43428dbd066e1d9c399405392b22282028c05100a609d24c6c05100c6118a035c46d00d6118a4c5c5f70c0a18422adce8d0ab510ae598894d0855262659889590c1911865188460930f08c420d80ab01091f0e7628edf0d4601bc35586b305de1f0c22686710af23d847a888b507463bc4364897f8b763b423b3cdd30b4a174c3b3497b8a7e1a2414944519652222c3b0828d0eb211423f8cd710fe235ca44dc48d1b9d15c6344889a85fb177c17e43ed8ae22a9c59540ef9d263a5407783ec8b0b1f3c3e680610b0a0f42349c6930faa1f224b9c973165925e600282ae913714fc44d497791fe240a087c091021d0236594830504f6023413a47b5965e1ed42c08975811e18924b9c8ad080d1ac604886b092372cb44cf891a92e30c1413a47b58f6a2cba30ec7d10c3925be16f88da91fb028c47e496d85120a0c59d496b814604d24b0c0cd12c1166e597817f0b3525a63c6877512160b7c59349678dae194a142cb29050a05fc13c49658b020df24b1c3db16ae0f5a4b0c305085120064008803051912fe74984bf1d29257e2c7805f07a125760668b2492b70c3c445842892af2c941708955964a04e4481495389a622e24a4c305059510be2178b2e92870be42a18a88885f163c217493f8aee24f654c8b26927702bc272846292732cc45168910926f06ac01a48339be20bd46f7432390660c8c49a8d6686470c8c6bf49359ae235cc5c38d5e92673aac7548951165924c63698746805b0b7c07381ad0bfd00a6016802903d10d1e1a38330885f2cbc2fc842e836306c43d7492f945a111c56b492d8d8614ca495c013001e2cbc37385f9030a0c4a063c8ff00e2019406344759dba3d4477883a31169082e6a68661164e35ec6be820b1abe1972167c0db05ce11d41674929965a27f431a41e7964e)))) (q (q (ReplayFast.packedGroup 6 0x3da477c88ef1002275c6f1857f0f2228d476582671d750a1e05380c081db08940e840c1966228b434540a7965e17dc2768355164e029c0d381ab079e118c47980ab15bd02b621a8ade814f2cbc1aa84ed0bee030459489bd164e029c0608b2904522cbc2fb8f4909da16342be8355164e0b7c595857516a60a1c209862d08c60b343e180ad01da2454373849c850f2c9c59482290bee0d5416f8f690552242c2e18856814f08a416f88f3014e2c9c16f8b29045217dc1aa8a74814f2c0c1388287014e0ee224ec5db0bb10c764b6825e85532c944fd8ef916560f9c7358ddb1a9a0c94191867d146626bc1058a2b1b521a1419b868f1cfe1a5c4158de706f215847458ea114161a6c59485f70b1e357c32e84ed1f2a3aec7648267146a1e442bf8de3093a02bc15442679e723b4476e86a300de3b143648ed90746149a060cb2f0bee08a459284ed132e099c593831d018208a42fb8355164e0b7c53a40c193f60b7c47988f111de0c14582842509f20c0c49e80c08a4f3ce41cf88b51eb23d6c3be85270a822bbe3ef883894eb242c2de8856863b29d4516831c94eb2c945978b2b09da265c13382290bee0d5459382df05f20c745808a7515c227ec11485f709da0d5459382df165623cc478890b1592170c577806b04e20aec2344a75845217dc1aa8b2705be16fc2e3850d059a01ac4c686e7086a1a940128a7502ea280218ecf951b5e2c94597858f09da265c4fd82671df208a42fb8f49135e35346af865d06aa082c5158b2705be376c7b488f314de0c74582885305762b2456f80e30c4d2b2620d8ac8960b2c9c53785f706aa2cac15986c3096a2bbc20c8991090e09c427f81d1090214641b64487814a121c2324aef86aa11b403580a10902264427f431d96560f9c7358d4d064a0c8c33e8a331b521a1419b868f1cfe1a5c6de87671bce0de42b08e8b1d42282c34d8ed1164e14547ac8f3914ca28d43c8857f1bc629f4469831d1d75265e4cb8b2684cf2c9c49f8229165e17dc7a4858f1abe2c94276858d06aa0b7c17c8b0115de099c5188b2513f62cac11485f709da0d5447988530d8612d40578b050046006c05783050946269a582c4650922121c27f426785f22cbc2c6858f1abe3d2459382df164a0d5427685f7045224fc5958b0115de27ec2ba8a8911e623bc18186c304ce109458282b301c61b9a582c0c1160705cc4184b01945a2a2447783030d86242c57bc43d0b86118a577cf9516560f9c7358ddb1a9a0c94191867d146626bc1058a2b1b521a1419b868f1cfe1a5c6d78dbd0ece379c1bc85611d163a84505869b1df22c9c79c8b530cba0b7c7688f6915de3d647ad877d012e29ac29f87df151a1a74247806f1516378c2bf8791146a3b2c76e86c9074622d429384571dda3b647628eba95df2cac1f38e6b1bb6353419283230cfa28cc4d7820b145636a434283370d1e39fc34b8daf1b7a1d9c6f383790ac23a2c7508a0b0d362c9c79c85751da2299451a87910afe378c5458a7d091e35c410b8ebb06392bb6076862695cb158c6b94ac381d60b324dec41b137909c65958b2715be004401f89911139099e114835505f6099c1388465096a2b0c23f85dc95bf0f3c2e0827295bb3a7451a480396622b9c401860095ab0c441a243bd877a0eb236ac6d50ca52b4e1fc896c959f0c941918a331b5220ec6d28acf15a319742474acf99be0672233c06900f2119a313cb2b06ea189a45ccb2b0fda22e2566c4f1078627a436883b6917322e41db4353819a0d4a565c4c7076d085e7728ee711a6121423f8216959302ac2314ac38bb6121425a80990d9e097612e8b7304bd2b062478da4957f2a6c1494abb891e199a55cca8b1b9e123c24182188bc33b94773877b0bc12ade2af8ab58bca1132559c82715112aae73a8e868bc327042f04aa99d0e3b64553ce9d154328d47624a9b86920f7c1ec40c18bf60424057841914c603042314a9383a600141954a9182ea0eaa546cd711ae6086415e84d49517369450a4a87800a15723e0c8b51f2a1f02352c6a5164d12766d88b2913ae2bc424e4a159b5e23646dc8a1494cb3b447658a64950b3aec18e449d9b622ca44e389d7091e1b3c3af876d096a0f0424e4a8395c22b5a540cde30afd0db614983ab06d929f600f8023121e08646e78a77891e36946dc4089811218c23cfc46d00d61e7a539c34f08c529be595804507ca0eca536c0af0119299676e86a30d9201bc1d186ab116a1f067a88f610af21f02215cb31100210aa0a7c14f16750ede1db8b2a94c70d3c198491596560dc448a87ed076920d659583711069115603583aa85fb2cac1b8845485e70bcc17e4455922a0bf422a4a5d8f2228d21dbc3b716a60ed232cc6590af5291e5238488932f0b7c4cb4277965202bc594896d060209da52ac8b115c20822527c581165d29367ac8a1f1eb5230620c88c0924b09a4244437f9d8e3b644928eba80b30164065837e82ab05440aa46718ce209ca01ac03d0069292e20984bd01b612b2453c0af114d292633c86b4947b033417085fe94770f9c73448378bb619020f8c83703e119e6337867894731fd43fb828c873b2cac25e83ae852b371414a8dc6809b01341ce8ed10b761ae24eec0a3052525c64b88b288c3f1d6430f48ad964e1dd454c8920912f2cf4443c88706b9155640389dc8aa7) (q (ReplayFast.packedGroup 6 0x261e52a8b2c805b18bc01645c180221702488c91116610aa62ba82a88feb1fd44f94035819600d2392c72516591dbe064898687171dbc1c54943927e250a512ca2515150dfe1bf8b2c940f01e450349c7938e2a2a576c1ab15d9192618283cf015e02b432485d7049e0a0249dc1ab1275189e0d586269603115c35b8eec941f08dc2fe489f8276227a47bc2310116096a2ffc08b0c990cc616f88e30bfd04ae1a18330813f02a40954089813e0222420ca0f11ed068e0d1819f04e515ee420857a90b7222c3f9885a95bf09d4034827c95a7373c3354a25944a271a2d4cad3094515fe2d4857e8bff039c2ff46ed8dda2c92564ca9711622962561c6f10dea0a32169c2df04520b4a55fc21d13a50f2e1e583cd02552a862478664950b27f425a436591c60d92523c9e9148d29d618282370595291e378885288f711ec17443b587560ed2522ca45148d082e1058a2a946b3a7c51a47338c5a1cca2fec8e30bf9299637d885294c739cc38045538f12154a512c9151b9d275e139822710611e463c88aa088ab0d5422a45e580f211920a5ccf1029633ba226c2ed0abe0bbc2f2838f089a0d9a4dec4ed1591265e47888ef0ced24f6595804709a615d41de493b81c628920a7ccef029b05340a74937925a0a3248ac5d31b6119b6336857a9227238c166463d834e06ac31e88e2913700fc1d9482f91362ca23e1c3951ea11cce2708371149519b655d866c84cf33246a68267091e001439946799cd62cac73f83e70cf118f61e78a62839b073431e45eb8bd610da380ce8715b9029e05388de884f0c1421342d785fe089416b46eb951612346e745c58b8a16bc12d46e99dca3b9c242c47f090a2cea041c0830eed072659885f703911a2e114850d0a162b0a32dc2ff05a9147e6f38378899b2c9c10b86eb11a512ee23e846484e33d644bd8f5a814f09c40538b3111de23c422386dc84e32cbc2c782708553185c25d82f284e309c459784ed099a0d544798b270bee06ac0d383cf0dd20aa2266c3550bee142c154cb271592238a138cb2f0552029c26688f304e223bc4788761111623a41aa88f30f122c9c2fb8b2b05f20b7c114865b164a1bdc4fd84ed0a3e1a2c59380e30c4d1a2e1e782bb160a214a28fc46300d602c4496828d0eb21f143e6806103ce126a138cb271652088c5818a6f06aa17dc59582df09da26f433e82710c4e008415b8530899b2cbc15480a709990e7659580470739133629088f30bee133447488f111de143c479878905f2222c3b0868b0eb21e3c3e287cd02ee01845938a6f0a1a147c2fb8b2b05be1a940f383cf09da01ac55f468b8a1614345938853056609cc0718626899b2ca411187010a16143428f85f716562c9c16f84ed137a09cc01f83b301260eaa154c0a705f21a2c17c8b2705521e3459780a7050e24fc544850f09991a2e5988789050d133611482c70356069c0c04315862a13e454442a9855223a20dbc5f704e60f3c0db42a9965e17dc5938b2b16a624fc05382f906aa163c3c48a8911e6143c15482f1099a12f420984e1076e01ac1d58175012e1a2c32f44cd84520be45938b2b014e2cbc2c78789127e2a245188853056623cc51788ab159a0aa428787c3056623c459382f111e61e241aa888b0ec2033442d86d50f5e02b40b981d10cbe06243e287cd00c2158c1ec809102720e8426647c396521ebc33e468b81060c4a154c93f0f122a245188a2f0bee08a459286f309da1e244798355165623c442989fb0d8612d41548b250d860d544458761037614cc05884870942124417184fe85532ca424380af050a124427f40a791d20aa43e1821d165e2cac0538b2705f20aa4598868b0f1a0a1c3e180c111e6167453783df060a14c23e1c0c116511a8e6bd8a2a8d170aa405380c106a62ca21dec3bd075d0aa65978b2b164e029c11482a90356069c1e780ad011622ea154c0a7165e196c1a982a889270844249467d8dce2c0c056465b84522cac59380470dbe196c1e780ad011622ea32dc0d70c4d0aa659780a7055236bc594822912263be42fb8d4d064a2cac1f3858d06aa39fc59382df1bb639ac19182f91ed224fc2ba8f390d16033427682d5130e02b40b981d102de197c28c82171e923d6432d8ef904522c9c16f8ddb1a9a0c941918f69160219f4515820b19be067232dc65b12aa082c1d58a2b0cfa266423188f3024e0f6233eced1146619f47ca8a848d172c9c59580a7008e035c49b452789f20c0c54442a9964e143428584c5055224fc31389870dcd0aa62878b2705f22a243c288f310a60acc3d786e6814f029c4744287927e28b4544426799922c946a68b27091e0a9c3af855c814f2cbc14380a71652180c1aa8b2704ce06ac0d3833f1275099e5948b2705be20ba053c267050e029c4d7820b14562c9c59583e71cd6376c6a68325064619f45198da90d0a0cdc3478e7f0d2e20ac6f383790ac23a2c7508a0b0d362ca410e8f9316623d2459786dd1e720aa224ec30505a90aa677c8b290c0636c47b488f311e223bc537880113ae378c2bf8791146a29947ac8f5b0a321c044bd426796560f9c7358ddb1a9a0c94191867d146626bc1058a2b1b521a1419b868f1cfe1a5c143882b1bce0de42b08e8b1d42282c34d8b291b62029c7c98b311e922cbc59382df05f224fc36e8a2d15121e343c5882f1bb6) (ReplayFast.packedGroup 6 0x2ca4188840282d3000c30440458c5a011208cc195032225ca07fc6ef0aa903ae6e28dc7054a2842022c03107062cac0538b2f164e23cc37b8acd01d623bc47882c705722cac49d8619165208a4022867c81d7163c3c488f30dee0be4593888b0aaa214c16f82c705721d643e287cd00c221a421d83ab02ea084432f40d195ca35c2018c8df165e2e4404480d1023200c45958b27172202247a480d1165e029c2dd8f6919be24ec07580ff11d239fc47988f111de050c0b4876f015905a67ca8e6b1bb6353419283230016366c6d38685071e2cac1f3858f1abe359c0ce865d13e6368c6df85a50a3e158434a8e8b1d421a6c593893b0c5a3be45c88cc904ce19943758a811ce63a1c56e8a330d3e02b4159830309f2250c5378f3900de2a447ac8f5b0efa09c45268a6b0a2e14642ae84830eda19240b4807482332cac5948b2705be18645c88305084a069c08c88f111de011431e41d7834e087a0eac8e3084905c67ac85711eb505a66d7835682872b84486811c81ff00c45958b2f164e24ec16f8b9101a215f430c815d164a011c47988f111de02b4159808b060613e40868943108a176c54540eb9cd6376c6a683250646002c0188d9b1b4e1a141c78b2b07ce2cbc2c78d5f1ace337c0ce865d13e6368c6df85a50a3e158434a8b2705be2e440448f490c5a03442be8b9f1df2186405385bb1ed2057415d81a7043e05c40e88173084a36bc0c4851905fe3d6479c80ff11d239fc7458ea10d3623cc42988f51f2a03ac13389c7150239cc7438add14661a7c15a40ff9e72366c6a683251abe359c66f819d0cba27cc6d18daf164e0b7c0d3842505fe0c3c5958173057639ac6ed83230016369c342838f07ce36fc2d2851f0ac21a543168ef90c322e442dd8f6902ba2c94665895502820a9c75d83ab138e199c22d8a811ce6156c515869f00de23cc45c82a50bb6278c1308583096e2b7410c8ec506ae3b7c50d8f950862214a075cb2b008e22e42ed810111b60ed2018cb2b172203445978b2700620b9c49d80eb1cd6376c6a683250646002c597858f1abe359c5c8862d19be067432e89f31b521a141c78b2700620b9c0a08b2b1e920f9c068857d1df218640538f6902ba03fc0a183910576069c6d284251e7236fc2d2830505fe2bc428f88d90ac22a0434a8e730ab61a6c75d8a2b11e622e40b488bd11d2214c73f87f71d0e047456e8f95073d050e5978b2b164e24ec5958997056602b2075cb29060a10943c681a7023223c407580ac823b2bf43d6411b880212ba05acd7109aa35ca018cb2f16562c9c49d80d10c5a1864044857d173e16340538b2513f603fc59485f9060a00c449582bb034e06145238831084a09f427880b503aa075c09483bd02362cec1e6811d08b900c65948b2b02322ca45cf82f9165602b41598403015214640bf83c9026a01cc05c83ab076e04742ee814306da00c449f88ef11e2149a08cc3cb015210d2022cb290afa2e7c2c682f91656100c05482c30a3205fc1e48135008a01cc05c83ab05260db41db84b702310b0e5948b2b0566100c054852702fe0f2409a857700e6227207fc6c1132d03ae5948b2b0566100c05484f902fe250c2ce83df07860f143a840d18c5a3be40448f491a9a0c94597858f1abe359c5cf80a70b763da459583e71cd6376c191800b164e0b0c068865d11d227cc73f8da90d0a0e3c34b80eb014e23a45978089173e03fc05380e906d6265a07fc0cd01fd03ae6cd8da31b7e169428f85611d163a8434d8cdf127603341338b2501fe19943758a811ce63a1c56e8a330d3e03ac15d81d110a6146447a8f591f2a3ce415ac06f0d561acc1778367024615e47b08f51116a0e8c7788edf1d8a3aea07fcb2b165217e415a80e9058618b45938b25062e13c4479893b01d622340c28275023e028c24d40eb81be02b2044cb2f01122b84290850f014e2cac5938a0b00a724340294089965e142c286851d0a1e15f42c682f916562c9c044862d01d60b2c16f868b0f1a06ac54484090aee148c2ed82ff05f902267ca8b2f0a16143428e857d173e16340538b2b164e022449d81090dce0b2c17f876f164a27ec1e785230bb6177c59d84df117602ac04c846f134a12d2044cb2f0a16143428e85210a1e15f42c68b2b164e186408482df01120c1449d84250dce1e340548943050204d4144896d0506047435440899cd6376c6a683250646002c59380a7165e295445f8d9b1b4e1a141c7850d0a1604242de8ef91e7214547ac850f1e92163c6af8d67173e16ec7b48b2b07ce36bc6de8089164e2cbc595878512761b9c15988528113250c47988e90c4e29bc73f86e70d2e337c044819d0cba27cc6d187671b72147c2b08e8b1d421a6c5488add1d0e39cc5408a1514fa2ae413380ff06d92a46519869f00de1aac35982ef06ce048c2bc8f611ea222d41d18ef11dbe3b1475d4a8b96562c944bb88f71522167252acb2f0a422cac5938a0b96520c1449d84030dcd22fe3fa8b2b12761b9c1598852883f107c05041838026003c0c1468d8022003c45f43938d1a0e4a19bc33707251a3e346868e871f0cdc34742ef85de0e3a1c0c2ef07011a6e505869a9467282c7654a2b94163b221adc35b14650c8e1918a3286f337a41bc49f39afa28aa302c605165d07c60f88b2889b315ac26c45858682161210fc21f1605))) (q (ReplayFast.packedGroup 6 0x2c9c46f8b2b129e0c0c2a18591165223c4429852709f20aec30f8b9f05be24fc0bb86a5137a02b22bdc551129a2cc22afc047034e1b7a2adce7f07ce1c022a8c5511651147644587890a39155650e8aff1122183a2a8c0751271089616f822512150d9e7398aa886570cac00181d285df0bbc1b3451d90ca0d7228bc0a50265053e0a78cf08a2b19ac48a857e86c3033c1b044df90fe3a2a24dc7030e8d10c63d7876f04e5050e2ef8142800f001c59e441f8d96268c4be43fb85be096a1e6c4e715c2239a03aca4f00e90e5e074895487030e041cb43cb8ede016426143bd8bee28640c0422d831208b218fc7e112650b065dc85ce85230dc41b04283833a1972127ce8b02533a8451540cb882610c2050c0a90c61025e5318ec48113177c269869880eb237c1278b271656011c0448075097a107c595824f00ea12f40448b27008e0be45978031077a24fc3c48a890a1e072203ac089164e093c5958b2f014e24f42c68b9f0afa01d45708a2d0f12228c4a18b2911e616741ef8097019a0f2a03ac07505f20224597878911e615f42c68b27049e24f405080a7006204a406680ca8253033459387890b1a24f42be8b290252088c2fc82f1165624ec4aa8a3d060a0a1416083ab06621674422831f1171025e59485f9108a0ffc29d817f05220c4c2e4827880eb2c9c0538089165e163c3c48b2b012e23cc12782f104523ce44748e7f07ce39ac6a683250646002c0508ccb135e19846af865d13e636a43428d9b1b4636fc2d2868f0d2e15f42c6893d1df216ec7b480310282033449d8cdf1d760e4422d826706f215847458ea114561a7c03782c1066201d442288b91b5e0f2c1808283147a0c7c2ce4075845239fc7358d4d164e0cc445c817b042a03ac32c857f0cf219bc73a8583146a01d218fc1c7063d0b06178857d0b1a24f4595850f0dce250c0458a8b0896050e2ed8844811300c4053824f01122584594814281132c9c0188229049e2cbc49e858d0afa022419883cc82b333c40ac8cee80eb3e5403a40a181422c9c1278b2b008e0be405382c10a2a12f41fd42c196562c9c160824f097a02840238b2f00620ef449f87890c9e143c0e4441f85f20fee1de8789050d0b06050824f165e029c0188b27165615f42c6893d11e60b044fd86f713d2287447782f907f50b0659485f90582148424d40a1883e2b8451680a0883f08a41278b2f00622c9c49e858d0afa022419883cd819a0b2c17f88f311710cc62f48836849f237c1e68a2d05f2137c5978789164e2cac143857d0b1a029c592851515c2228c59485f9055208a4198824f0a4209e2127cb2f014e2c941e684df0a2a2b8451688a305f22c9c3c48287045200c4127433185120a0c41a424f96560dc420f8b290bf22bb40eb833101ce10242cc80a90c62093c1dc451595c20be44fd86f711e223bc224892f088e287450b8af3132a24b43c48527104e218444344df879a2b8451680a1964e0b7c1148b2f014e00c44858089034e23cc0298b2913be106405044d59462201439f87550f1d10c62fb85cc879b0f3426f84d5164a2c9c0538b2f0a42143c59582290f12193c50588ef13b2222c2188aff0e61137e1e68b2f0062072226ac4d5079a00c40e48b2e89ab2cbc2858b2b164e24ec1af8088879b2cac59280a7165e00c459389fb079a1bdc3c488ef13d2287424d850f0a4210c44b243cd965e2cac0188b2712760f3411482df089a060224dc9fb0dee27a44c288f10bee08a432084e708d20aec49d8180889b069c4854431951e2a54285850f0f1223c44fd893b044a1b9c50582b311161d84429835d0eb221843c7858914a6294424443fb8f1223c407f888b0ec2214c29384f906ba1d6454a8a8f10c21e3c2c48a5314a2161a1e6c50b044a02221e5c3c3144d00c62a88030873f3cfc7a68f630af20bb41778367156a157c7af8f390d750e761ef83b686db1adc4934357822e0d24232431580aa01da133cd9b1b461994375423d9dbe3bc210acd71042a35ca064cf5d089900c601888de8107366c2b689e3144615ea022c23d04cd00c601887890c5a00c41648b27008a2c9449e8b2f0afa0324041803105f2029c0ae80ca85832ca4111812904f1032e47888ef0ffa23cc59485f916562c9402382f1044625540948285075609e41db83b3031227f449f8461062a22ac362833913d2260c54240c9810600c4053809791e223bc3fa867711560daa041c0310f12020c04b8b2f164e0114592815d11e62ca42be893d0252088c2fc8b2b0196032413c8185015904a65958357159625b204bc0831652088c59782f9164e23cc0228b251656011c0ae80970c2e12f41ce886702160a1c4a1850f06da211204bc045164e020c5978031164a2cac17c88e9127a15f447788f11652088c2fc88f305e2011c0ae828512aa0eac1db83b3098e24fc4b6831504f20acc37d8185159a10ec02d80ac810700c4164803105822cbc2fb8045165e00c45938b2b164a0bc44aa80a7008e04a41d58175058e288404b81e90b56020a1b6c5e90bb61742094cb2b05f223a42c7888b164a24f42be8b9f11e223bc3b088f305e2011c0ae83b7076627f449f89430a4e143c36d86fb0ca20eec086843b108a01842ed87c504be04a4423404580620b24022435792da0fec2d442fd93760a5c3f642c380420ad605183f084cf) (q (ReplayFast.packedGroup 6 0x2ce5978b2902fe09e405987768c2320f4377412d825a2cb21dec3bd166104764ac811c8bff18b452545cf956227921f9c37307e510de21b8b3085ef173c598408985ee02221cbc6f7072d0cc61988b308197032c598451d8fe6147208cc19702310a1e2b782868bd326b4596443f966218446018600810f106c12080d3010d06ce20c81b2871321f421f4221844217fa0d8c389036103fe4a380fe86370c6c772420b8bd2082a453c01d0032086244ec023003e086244dc60308c922460c481f90f951b7e02386de91131c7c053488787b600bc1e847db945a1f6a434c28508922ca415a859290ab250c1d844b98e3e12e4596481990d62062420c5f9165d20de3a5832088ab11541aa83da8ea72ba45758b3c8e7f0be4544442188421d420b6c16d1661126e17a886b05a107a63a9873f093500ce01981e88a572cbc3128b7b0a550c6e773831a8ecb047c1e447558eaa1d9241aca99152e2c9c0238b2a8d33163c02f869912bd209e593886b0ee2153240ccb270ee224823dec9cb165118c657086308f6f1d3c5718a5e8f5f2cbc373834b085d1e8600b8011079e17ec231475b8d4617d410547519abe2c9c6a585f515a11d1e4ba85248e8b2cbc2fc88b28e631b44380471b965e0d543da434786660d1a380cb25008604ec08346ef8c7e2a02375ceef08ad0f563ff88888687258c1ea805500b60a4c1a182728dcb0a1427f46e3850a1b6e14983ab0696258a1fdc17707f51b4e4a683828d532cb44a687a08a2f04e428b41f5811e1e7a0f9c1f503e60f42130c173037a0982352c5fb10ad1a665d183d28b3f2cac46f4559966217dc37385d68a2323c442984f90b3d06ce2888558820727ec4fe89f702062caa02ec1b300b91a2e6d1882b1b7e1d9a0eac2e703a9040e59282e7020519f619f88548ce3138432cc35500d518fe4d786751ace1a8c6d28569144a099a318cb31129a1802003c9b7090a26fc00346298e8a1d6a28ac56d0a2917b666f81411085162e475894d0bee18fa2bfc50f1591021659680850c622c9404c89fb0969086610c85f5164d138e594827309c6061413e450585c2087440a448f99962c9466f81410105099e4d786751ace1a8c32e848f04ce366c2b6857f144619aa27bc56f0f79112600c801b003a164a1f4c82d147900de01b88f285432cc457082a0867b03ac1f4829a85431b4c30040598cf21ad201bc2a100b22cc427b805f006e27ec37b894d06b2112419e8b2e806f13a402f8b3115c2162c597835507ba0f7c4a685ed0a1e14143f580368bdb03940608b2889ef016459282e916522cc44a680c082db111c300407f87be05b202cc58b05420164592807f00be13b4597850306aa17dc462836107ba237422a41b988b61a7203fc059164a01fc31489fb0dee25041dd82a106b2017c4628b2e80ff01fc2818b2e80ff0a8402c8b2509da017c03f858b165e060c1aa88c1118a25041ee88dd03720e0c1d086e2887f2a8c42043cb8d8623ea02cc2a100fe162c02c83cb0ede060c33843f38ace0f8c2ce42899652088c2f6828904f506f61ef83e503790fbe3728200853737146e382a503a60a6c1f783f28543017c2c58b2f09da0d5415042fd85c6227214ec8630e9e186a13fc6cd102506f614e82fc82db0d241ed412d8efa272440b40e193f6182206ec11909ee248415740bf9152238204fc34b052501fe479816d0b161964287805f09da037403f809f09da017c1508355165d027e598894d15c2244430586011652181411582e9015e0c441f88b25070606f2040caa50e9e10fa03fc58b09da017c06e8659017e143c0b68911006f13b402f858b165202bc1888ad5025a027c070807f010209fc1008037094519660728658818f128c06382928cef128c24b4659965219640b680c08cb305b44a68b308ca3015c1ea45b5953228b452c444989e213a422444678b6a2cc2227c46705250dae37d836a85432cac1e888d4853b0a8414e829282db05b42818b2e82db05b42098951089d1926261856482db18ac0b64361965e17dc4c742e980be0c441b0413f827e0ba20b6c16d0a062cba0dcc1b90ac905b60b6832d0bee2cba31ec9011eb10436048810c818f02440634627965e17dc3db4437844617ec21b45f38be6280a30bc18704e9183e6d188d7150117a633085f50d45167e3a18a5882db05b42818b2e82db05b44a6844f8c56167c592838313f61bdc0dc858b11e6159446f8b2b07362784227459f8c5603342f44183965e17dc0c140dd818603741ee441f827225aa1c2c0c301ba258a1b0c4ed114d06f602b81b587ca230a0b6c16d0a062cba0b6c361164a1bdc38f8ae1145a2a645308a5902ee06f45168ae106c22c944fd894d0e3e162c111816d036a107c4518b2f0b3e17e438d8570837b1cf459441b580be17ec56a80af1032038204fc1bd036a09cc070809e86c3104c46f8b2b097a18a41c283608bd7138425645e983720c2448445d19b9e0de22e7c5db0bd5093e2b0824e8b932c9466589cc8a8f2fec2a345a99d421a6a2d2c93f14b1166604186690ba6278a0f7c1ef165d1646315894d1661162612080df059515463b18303890603420f7c5890aa20c0c0f78591173e25045938853057617dc49d89bd0159164659588de8b1315444a68b308af72cac1ba889a8a870f0c22a43038af615444a085f71296) (ReplayFast.packedGroup 6 0x27ec37883ca89d729b459441e9831606340c7880f03d1138e445870889ab2cb424489fd11a912ae17d83071675129e10d87d9164d0e6e5968941091105f63158b2f0b020d541b9853b07b61eec593839b118203340848b2f0b020d8431381890576060c1c68b29165a2c94462802506e623041af858106aa221c3f282bd00c218ac2fb83cd094e05f451685b308aa014a0bec9fb06be0f342fb88e70b1628b4429805302fa121c23444a793f61dd431589eb11d6214c53d86c30f960f043cb4183965e163c0c1444381c6037c59482b7015e06140db44419b7a374a21fc14b1525018e54b8062883b2cbc07180df0dce2cc448e850f048f2cc447788f102da1e72117c3d911e507f66b88d730fc61fa459e41f790d62cb44fd86cb11f607f40fb822f0472091c20e894f08a1103e3f88832840f23cc47488d6812b2cbc04a840f019a2c940738206881f2cc4286850b0211081e074820716590df64fd88f1033627a215bcb290bf625c2150ca990885099654c8264840f2534103424589d62cea103c9fb13d108064fa89e8812b025459741bb903e262a04ac0cd164a0b2415f80e901ce038c4788b2d13f627a44a6819b0576060202ec05d1661018e41a893f00c62caa028c051019a2c9202bc057040e0802028c245165201445978187058a0afc15b88df11d22cac2c788a90c0609d413c80a30242026c32888f280a31e241228b2900a20a8416482bf01d202545168a31165e2cc420785f9165a129c475864113f60c5c27388f114f2214c3048469019a1b0c0dd898310a214ca04ac095165d0ad649f856f1511025604a88df11d22cac1be82b5101e204442942b581be038c1228b2905420b2416282bf056e2cc42fc8b2d0c820ad400b88310496138a1bec663165902561228b2905420b1415f82b711be23a41be8831030a237c5958b290c0609e413a80950146047c09083ab087623ca1becb2b06fa2cb41228b290c060ad4509437d8cc62cb215acc0109e2038c06f827306a210d43c48245057e0adc25582b507da16041be84ff15320ccc03a43ed91fa2ca215ac4f116520f443538764848b0a8416482bf048a2cb406680e3164a07cc59688bb05760604597424d8efe0d72122c2451659091e389870f0969091640281f312b901460288b29019a2c9426a8b2d03e703fc429405180a203345924063941a19aa028c8e903e62cbc1f680e700a20a840eb8109002221c4430884b109a0b2415f80e9165a0c5c50b8063030107ce5938a991031018e51688b90eaa1102028cb2f05420b1415f805102ee20c40848b2f06a2039c46f8b2b06de01440bb82c505561d2c32f806301d209140f984f1062e2cb2122c789165e0d4407388df16560dbc028824d048a0b8c074824710a21f3c3e6806105f20f4459684f1062d091e3c488df16560afc15b80e90aa6091c1ef83e5056a0eaa123c35111be2cac1b7896305f21f2c030843b09e2198c59640638c0a17e45988a2d13121592028c8df16562cbc028818502120dbc07482b7057e0b241508b2f11be2cac0288b7b030e0614084806305c60eac1f283df000223c4051884907e1018e3c4818900c6154c596835112c60be429489fb14260eec21d8061023e01543e583c90fa201d419984a280c72cbc00882a105920afc2b28b31079e103a028c0e711be2cac59782e305420b2416282bf056e03a410f8063058a0a84597821f11be01445708b2c80a3256451682a1057e0adc14f88a300a209f413a806911020b8c59583ab086a28b40ca8193087e1ddc3d98a5f14b624fc38f8a6f0af60a4c095827280c72cc420785f900c623ac21a8b2d13f6042447783bb11e20d443c482470756028c4248274848f257c07484c108760be4030811f10de091a424c7610aa51596407881110a504ae20c812a87db0a8416482c51092237c59583730aca0fb42b7881890931604597481990322c9a328c3ab0b1e19443f2466b927e20d41d742a1965e19ac07180df0542212440888529093038c59780df0dce284c59642a18dce062c0c6880f05422cb23d2ca9510e2281456d86128eab2ab45478a888e5339fc07786968cd72cbc598850d0a160422310c74f0f49013e334848d0cd500ce4458b250e4220144458b250e42201c4294029805210ec02780328a77140c47a4535918e14d429d8844852b35cc6b88dc51b8e0a544248562846b08d4597461f8e52187a01fcb27165600fc3aa85e30c412426104848913720aba483cb2f0b02140c2d046df8dbe2c9a229c02100460dcc1d5834b0b02258a02ec5f708a500f606b803d00b92406111849690671e0c41982188be7188c2f9442b91de23c4215416382ca058c2ee85f2835706ac167469395621a4a47ac56f06e61eea150cb31128a0a8246dcb29015e1ef246ccb2b0ade011c2dc43418fb20d0246bc4ed06aa257a12bc74f1532095a46ac6370b0e026408247e58fca0a4a1b4c8e306d122fe2828b8306a522ee57e88b885832cc41608522917325145168a8288df0d54276846e91670b7c48348a98622017c100438d965e0d541c64421935e108243ec21d05c21f72405c80b054e2c9a41ec355113518ce12181fb0c651d56593803f01251456246876316510d6e1ad8d7106460c946a68d4b170a35ca16cc51504cd0b5e16c82d68ddf06343aa463f907a18fa02ec01100b9))))) (q (q (q (ReplayFast.packedGroup 6 0x39d42c145cd92a225342e648c18cce2aec0a380d08583139c16042d585aa2e0c16847bd965227743de48a39eb229a47ad437f9da20dfa32cc5f70cb112fe25f83e71655223631f82ab1a9922062fa828315751c966af8724881f103c55d487f82521d6c437c9ff1d0d214601e8272865f02bc197434580b60d12426cad30f0d0f7602a83dc90972b043dc8660907f0f8426d83da90672cb40cd84b4906323ac25a482f9336297231fc63f0d4627cc49a858a903f278c10c8aba90332a844cd870f101712343d0431b88ae0c6c77647eb8d46195c0ce47e780be1f123edc5f706aa26f23e7c71f0b810a3e1aa84ed051d0a7614e8b2689df147c221430b8bde1e5a147c30b09de09ca051c301051e028c13d47b38b162aea3d4c6f112591e866d78aba8f3b2ca46d8848d0ecf36e42e8419d833a1a8c4f9893505051c961538d6713e60aac6a682828a8f151c59646818cc22b042fa8d4c8a8f22c457885470e49091e34082468cdf19d43698685072219ba3b2c6750da61a14415866e8973004438f84b9017a12bc2738558835f0a9c0d7475b9d4628aa3a8cea314651a6e751869a8e7b3a84519466390fe198a38bc87f1d1915862b086628e27158474643799ba20de2387cdd115011c266de8dd486b70d6c6d346ef86b636a2005c35b00150c8e1918da68da70c8c6d446758646002a332c80b0cc9199e40586668cc3202c6d2463f935e1982318c9af0ce906760ce86608c3f2004369433b8c9e0cea027c63f009d028600680a082c728e430f415f82be058a16cc909165909de31f82d8807308a401c4265965202bc1dc417b8c622cc20b5ca2d04c900f61ba803c82cf063c377416582d605ec0b3816504ed1be63ed8b308ddb251c4b341e9946e07a21f9c3f31655091e34282468cdf147c19b4247848e0cda323c20b1cd6237a174cb291b62123434342a7833a19d2126ca2d0b2d085e5948db1091a1102105c217064a0c8c3238217064a0c8c00586ed049a0a9c0128217064a0c8c66f819d04160ba46d4868f10761be46d28daf0cde1d42376cd9b1b4e1a14347868b135e082a323cb291b621bb4246868f1ba636f46d489af04150e465948daf0ba61102153c141049a085c1928323135e082c1748da90d1e20ec6d2851d1996337c153424d842e0c941918ddb071e0ba44d7820a842f35344d786750646002c3238217055636a4342868f10561a2c41d8d9b1b4a1fcc6a68863111609341c846ed9b622ca4005848d0d0d0ba60058da90d09085e32389af0cea0c8c1748b291b5e085c34786f90cea1d6c3848d4d10d6332c37647099a9a1c24445824d100a201c429470999961bb237ccda91b7a1d9a376ccdf028206ba323c9af0cea0c8c0058d4b1a9a376c1c786851b520aac0d08ddb071e033410b83050c8d1b4e193861e8d4f203c42942179b5e2ca400586870d0a174c6cd8da6841b085c106820f0dd11a5605881b68cdf017c56a441f819a0c1420f4627819a227a30ac049008e18522adcd711ae6229c3f38a4c88bb156c4768adc807308ac10e87a9165100be017803908b9187e14687410c3d0fa631583e88c032b7451a89ff0cdd13ce279837b8b1a0dea2cac9e30a87229c3f88a92885f2cbc1a8842e8677152c479833a8403285c10042c195c60b02270c18908fb1be43134469964a1bdc376428b907e0a2c59440a1844e0282190cb2715320c82221ce7f0cc61a5c51d85608437086c23e41c5838a077a210c175120104de09d8055026d087e59882290ede087c0198b2e8677138419d441d834210e2162c139021d0afe07b80a716590aae6af85f50a75091e345851e843f0b7c48941f7900a1e3a012c025165d06ee210866682fb154c149409590c221c459e4025819a2c9415f82c9004a00cc0be82c9057e01440128033000203345928355012a13c417c85810afa163451687a50f120a843aa89c513aa23c44108447083a2cb45098ae1014e10642ec87ad0e3e11b42ef826d037505f60be80e70da62cb20bec17d05920afc028802500660d5404a84f111e628b400b8011002a0f4408f8b2d0cba253412341bb800e12220bec81f0bee284c5964033802e0044598850b0301009602880cd164a0d5404a84f1058a0afc16480e9083a009459888e70bee139c59685cd13f623ac46e88f311be23c4595817d02120aec44684690066221c24387e480672cc42fb85cd11d6239c2738b25165a27ec15d88530d8612bc38f83c10f1223c447782f90af621ac54c82a103ee00cc52187971652087c30d402591e610740288355012a13c416282bf05560b240dd82f90b1e160446f88e9145a1e244a18b2b04ca23bc47889d5164e111c38b898d0d2a18042218061004a09cc2ca81d088870f642a18051019a2c9404a84f1057e14742214543932228042a185b300ca01c423241bb883a0afc1648a2d0d4e06ec1e68b2c8d4f0d5404a84f1083a23a44438747083a01441aa85250c4a28b404a84f1019a2c9416282bf055603a43cf891d11be2cac084838d00f62ca439e851d0cbe23a41ed891f09ce16cc3f54595831216543e24695879a2cb2348c887052519ae3cf86248723337c59281410721198e348869513fe3a2a32ec273079e29ca328c4ed015e0d3c3d0458b935e19722bdc19b00e915964178a808aa7030c07b846c8a77359c35143cb964a) (q (ReplayFast.packedGroup 6 0x3b141bf87a8835f06bc446437f9db20dfc4c488388f032cb459789391652180c10e826509d602bc597892d06aa13b42c08373107a01e41d5896311d119fe1b984f68c431f5433f86208a5b1e0429647cf91e6268a306c7cf04e511de3ac84768c0f2cc4303860c8f530e8c1d28f390f511ebe0b88191102d1ea679e87a912ba1acc7a487ae8c0f301c303484b86aa221a3e0c6611b711cae07489488d9317dc055846e828f33244468b2510962b046788cef028e1cac0684149917a09c417f814911090e7e7688ec51db21b241d186a100de22d43e089e70322244c0b8877b09060e7a496cb2b11bd1fc639e8f3913ce1fc2145ccdf1b363324592892d10320a2c4cd49919a9a19846cd89008b2b120c4c840839b36352c6d7866716522c9c2ca8082935b0d1c139428b90860a2c54349a386aa13b41ed43d786a20dbc1eb49959b36352c31f8da3164e00f41c3899b0906366c40c899b1323145422b49479db22424553414b9b36337c0ce8da31b7233244a3899b0e1e00140e9814b0ccd263e6cd898e883b0b7c20e498f9542202a4a3c19d1b4633245928db913361c3c1458946931b0eec47986e492d710d44b5434581c60d124c4c72d0cf125f6191868489fb1f7c4f1402f805e13f24bcc78d0f12109a4b5c05b087510fe6cd888d1b4636bc6dc8b290e1e10fc3d9492789d20d5433e481f861e11aa3d9cd5f0f651f7e6af8b271a9a162c4b5476396520c1410e801f00420fb45bd87bc8e5b366c3bd88d10fbe207a26ecd9b111a368c6af8b271a9a162c49343039b36337c5938daf1abe33246a6858b12d622346d18db916522c9456984dd0ec61cb418147df8516243c3ef4975915a25ce4e482ae8abb25044fd89e901d229d226ecd9b1a9a2c9c6af858b0aba22346d18db915a6120c26e496b95761ee42ae443f9b3633244468da31b5e36e46af843f164917f602882df0bf915e6142857892cf066c36a48b59da21b2476283a31db21f044f3877d12ba127c39e883905de3cf445a480b8ba2202c1bc457987da03ba18dcf490b7620e43e18f390d5e0c6c2bc47b3964e352c2fa87b288bb366c39d86871dca3b9c3bd8ed91382034476287c708b9258638f8586918328b44af443f924e210c4cd872d087d15766648b2512c22aea26ecd9b199222346d18db9164a15740ca81970a2a13722aecd9b111a368c6dc8d5f0b160344460896689bb157426e496784ee10fc56949618ebe199c46081970ab90c0e6cd8d5f15a60c0c13b48179b36156c40b8abb0a2a278a499cf3f0f512406493893312021ee401e495f95321dd4544495d9e921aba4a3c55d0ccd24f654989e292671a0c493492d9032266c421814b03a5249e6d78db91652266c2a88818911b18c444649218dde20aa3d7cf4d05de3d8c3d745798d6624821cac12305dd03264f38f610af21a7c41c806f1e7a0e547a680c890f713b405781368217042c481887a8873033421c46578cae18fa45acf4d09723d8c2bc48799ed215e235cce6b10fe22d233dca2f0cf512b679c877282cf059c157415784e2055c45e4377897a0ddc25643a993f221e41d4439f9072278c35786b9073d0c6e7a48f631e9a0c6a45aca5d116924863d782ee8caf195c29d48c989720bba45acec50f831a8476c806f0ea21f02437ca651192214a417ced912262a9a0d7c19d0cae06ba3e0c6ab07461f023f8cf6105de15e425c47af8af2048a35dcd6713e51ab635d8f5e872b0e5435647a9872a3d4a3c1c8b50d591d4676f8ef28d433b7435046879dba3bca33ac6750d0d1a1633a86848017002c34246b39f261aca091cf9302451cf67ca86b28ce73e5433944b99f2a048a1a6c0990a6505861a68b2e802b005425c40ed801e03b208ec7f90239028606f80a082bf05840af45698cc215a2332c94f0f51028e0518b28807b1984332400d801a00f2330c63f0cc11a8e6dc882f1d8906be0d786a28cd7116c34f442f965e142c217423b915e29ac52b419f80be2ca41888b2f033e011659481870089067e3d78b29165e19ac0c385f90b1e067c11d83ee8cd72cbc373842f04e511a659289fb08d113763338ad282a322f40a8817085d3002c174434d85260d34335440f881e278a09fc4dd027d19b66d7866c88af1e0c3f884568d933b443648edd0e7a21bc3a848a3965e081a396ccf10e5a33ba31ec63d11462cf248fc50d02dd230e47988c290b71e2442d445d9cea3a1c22e428b9b8e0a2c6e249158046008407749138322064c25f4911832e066425f49098032006c077445792f208621bfc37f08ad0fbe56f83ee92032a8434146018c023b123f5cd670fd523566d888d5165123f6560879c91f72b743a8411d95c604723adc4df0eb521fe739887e91ab2b0446a48f595822a823b3cda30ecd1ae652486b890ff1c5c43f484d95762132127c3e7049d09fe1aa84ed0d3108160128dda81ef2cb4102827e8187030c07b846485872ca400c82c28c2f2ca418886169097357c3928843109523b64a68ad68f8f2ca46d8848d0cd90c6e18d8f3c8eb704a43e3875a8c1f123430748d59b721a0e246899a80971a0c0254471928211c2086cb2502720432463c5bb1da23b62462c30f111609ea10dcd711ae6085410d8218851f160414747e78722366c34547139ce61c4a235c0610fcd11962328baf08d50906120882c8b07) (ReplayFast.packedGroup 6 0x4640848b29005a08dc59785f900ae18ac47483ed145a0a1449683ab0f523aec0178b29005a08dc59785f9029e15e46ed86311b360c8c10b851f164a015c596862d0c5623a473f88df1cd6270c09485bb12822b8448d89fb023202d46d8892d00be22346d18db91abe0a2c52e8ec5047a0a144be839307da1ca422d8ef9074605c466f8f69091a3d243ef89e30cf21adc79c80c882132c9c3ba8a990f2e193c19088f30e9605a421640bd8146237c73589c302521a7c05e8b2f005a2ca42fc8237050a18c4191821712fa376c28f839307da1ca422d85791cfe39ac4e181290d3e12346d88f49125a017c446833b1b461a8a05ecd4b02962974762833a814705c40c8812c80af00bc0168b2f165217e411b8b2d060a2c944b4894113f6028c59380bd0a161434084849b0a9a22b430480570e0902f65978b29025600b42fc832d00af116402b40a382562c94596818713f62504594802d005e08dc4748969165e17e4142892d07da0eac18282cb0b121574169893b11c61b9c27881a706de190419686e508760d0c27380bd000a028a095cb25165a27ec4a08b29005a00bc11b88e912d22cbc2fc892d15c228b448d8119033e2c944fd802d165e2ca42fc823707da0c14496858905a624ec39588e30dce26341b783330255067e5938a990f2e2594190874b055e000c21688f2830f2ca4016802f046e23a44b48305165e17e4596892d164a274c0738869164e00144a089fb093615344ba414f964a2cb401689fb12822cbc36784b5134a015a051c11905f201d4030811f0f2e224413a405796520c142fc80af08de0d1418d4051965e140c3ed865100a100be0178057005e2ca40168b2f164a23744cf4057965e00b459485f9125a088c142835509da1f6c05782b7030a197402d822f07ca1d8c1d540518b020e3414740458de624da017c045005e00b45978b290bf208dc5948305164a2cb44a0838313f61bdc593886b125a0b0c41388ad131a1014002854e808b2cbc0168b25165201140178827046e24b459689fb164e21ac45680510a06143c2fc828507da14b2028cb2d119a14a430440458c5a00b2017cb25005a2cbc496804500ae2cb447488f30dee0c5c50e89fb11de0eec59480511276028c017814f128223c437b82010f121a9c5708a2d0f4a24bc3aa829e829f2ca411b83050bf222cc21681a712e214841de40a38a0613da02bc4e9125a0dc45948b2f005a01142fc82a90446014449d8305116623a41bd8869034e112421684090afa0a44258896d04f20ee429080a9068e17f2022cb29165e00b42fc892d0146163c0228187062210bc0cf81a311520dd402b820311d20fbc36d40a3964a0bd437b8b2d128227ec18b80a310ca1b3c5788469039a12d412981a50c12260c3fe874d0672204c381828d04921182051cb2505ea1bdc5968941005a27ec47983831cfe0eec66f8ef905aa33244468d5f12420ba449683e70b762cbc59485f91b623aec7a48d9b044612341428da30f3a36e41c9844308b618ac02882b90c32188c01c8f69005e028c1d588df085a10ec735857d138604a434f833b1d8a297456981bb19de053c089828887df08a456f433b847a0e8c1d286ab0fe10c6e11983ce85eb18b401642d5805a18ac3c48b2d128a2c94516862d0d4e1bdc3d287551172080457c829f95e602520d0cd711ae608542a2402d96620cec4ac802d0dba2cb204ac789012a225a016c02d16621a9a090cb3115b22bcc30540dd86a209ca050c8770c4100e600c8762805b24b419d8b2d1662251459788e901422b840608a2d00722ca414f8305050a0b0c1d58121125a0f9c06e8b2d06762cc44a280c10c62366c191821712fa376c28f8393005a23a42218e7f01422cbc5708039165228b414f830505860a141d588df1cd6270c2d4848d1b623da466f8ef90b76017c4468ebb1b4604a46dc869f13362974762823d07460e9418d86b70cf21ea427e41218f522c9a02fcb29060a163c02f8187083a185c0d0812107de0d2c34c40dd965a1172050c33b166223a45968945165e24b41b98a7f08a624e45948305043a2b8414f8285058613b427f402d925a0dc45968b3115c20cec4a28b2f164a0304516803916520a7c07384e9050a0c1416183ab01420c140738039164a18bc01682d512d227ec59382f512362a6406e40a18a5a2c9c55f8427127625e40d388e9089221a43f282f90bce27ec2528499076e0ccc18c80a104e514b61b88a990eea152c4b284490db5146e59388770a59028e7ac8f5b04e214f40518adf0fda146428d896288bb2cc4516842a885b0fb437143dd860a0d1433e437f86aa121c1d583dd05250cee3c08b2d165e2cc44968a2d11d224e45098b2904561a9c3e7892d0f022cc4596833b11d20f9c509822b15c225343f78605127236c459488df1cd613b473f8ef9145a3da47688b2f0c62376c13f80af04ca13ac6af888d107a3aec03c89210eca0eac28f86971386116c09486a10f5235342c5842d1b3612346d18db91336297422e837e8f9f2c9c3d483e507be0c1429846a790221a9a216cb31129a28b4216880310a51ea63ba8a990c9e1f3a19dc7d3165e2ca4057830504661ea43c08b2715321dd45988a2d124e016c19d47d392722cb2185c7d30fae0c2a3d4cb2d165e24b41aa893b127219f62728b29015e0c14119867c86ff))) (q (ReplayFast.packedGroup 6 0x5c0d382250196067a071c8e9165e24b43ba8b25165a27ec1aa84ed005a17dc4798853039a1b0c1e58487078212bc11c879706421d2c52182af12ca000c3a386da81bf24b401688e909da2cbc00080790eea2a6459682290bee1f6c1aa843501be0ac400880e300b613d4147843b0afa16343278a2d09f20cc432083cb0bbe05343f682ff0221037e59783550bee0ef41e78a2d12ca053a03ccb2d000224b40168b2f164a08a42fb85cd13f61f6c0178b2705be24ec03c86cf017a113400a4079925a2c9c49d800105be2cb40168229079a01e44968b2f000223a4593867f05be2cb401685f70b9a2c944fd835509da039c209837105520a4433887b10bb2053c25885db057e029c2ee859306320a5c2674079800e005c0d3819f0449001e49688e912760b7c5968001005a2cbc2fb85cd164a27ec3ed835509da06dc1e7801504e610d403c80a50bb2053c2ea8099068e1c7c2ef857d0b1a13fc2c38175090a0a5c1314001800e24b4016862b11d22cbc11483550002143c28685bf0b5616f404281e70ab10006592802f005a18b400380df0c56042412482bb164a2cb44748b2f125a00b454c8775049228c43d483e50bee23bc478818d0a4e14bc3a1814715322cb4496802d12822c944fd8b2f045217dc017893b079e021403c8273002a1c7c00086c311e214440d18a28828f0c843ea8a1f0a9104265928b2d005a18ac316800711be3be47b48229005e23c4477824903460aec4968b2f005a2c9c474893b079e021403c871f1d7639fc1f38e6b0c6209fc44686d30d0a337c6af8d4d0b16051c41d868f0d2e116c59689410b762c944fd85f71e92175c79c84e70232246c05a898f138604a434f806f0736269423780af014a0c0c0518a5d0211037e59686cf0fea032457881a513d90216596894101be0212124c8ef165a07340d2cac3130a0c5a0d1c4451175001e597802d11d21f6c315892d06aa001c2878202800f23cc496802d0c56001c47788f1153223a43ba8b25165a27ec01781a3165e0d542fb818d057628c42938965030e13d41e741a390a6066c0d186c30fee2bc443b874f014200c20d1c8e9165e24b413f888d1b36368c016862b0c5a001c46f85f50346376c77c8f691abe0d5427685f7165a2c941248ebb11d239fc49683e7165e09fc44686310da6068c6ed8d9b048e1a5c22d868b0a3e001c01687db1da22c9459689fb0c5a3be43158f690c461864114835509da17dc7a482df127606944af88df11e2214c0e68a2d03361b0c1e58487047205c466f801503ae10fc79c86b88493214c0e68d4b0d860f2c243858b047220640b88af71e923aec76888e91cfe24b41f38e6b0c622cbc13f888d0da6366c345851f0d0a0e3c34b845b1e721ae2101c50d0dce079e21a8173927613d408fcb2705f2257a018c72f1025005613980150159001e4798b25165a24b401689fb11d22cbc1aa84ed0bee001c3c2878b033600c43678af10f4605cc4194031964a2cb40168b2f000e1e141aa84ed0bee047c42985c30d8610f42314007964a2cb4496802d13f618b44748b2f06aa13b42fb802f000e1b3c3fa80c915e22b0c1be89d50f4605cc31a4007925a23a4593893b05be00b431186190c562cbc592822906aa13b42fb802f165a069408f890d129a28b42e18ae10f5a1d5454485d5029e2bec54a857d000e00c20b9c0310e8e01fc1bf4007800e258208fcebb125a23a41f381a31bb618c4597827f111a1b4c6cd868b0a3e39fc01688df1cd6270c09482470d2e116c6af8d4d0b162c9c49d87db0c5a3be43158f69164a13b45968f4903ce3aec4748e7f125a0f9c597827f111a18c436981a31bb6366c123869708b62c9c49d82df005a1f6c3168ef90c563da4311861904520d5427685f7165a121c10185ad08320f3c4718173123e098401482930876124408f81270849080e2768b2f06aa121c318888d0da6366c345851f1da23d242ea899f1382137479c81710d71079e0e682bb079e09cc79c899f0cb20d1c6d784dd043229747398abb073d07364788b2d13f6214c3618832834b2cbc1aa85f705f2061c4b185ad04c20f3a0d1cb2f005a23a43ed862d0c5624b41aa8789058e0ab40cf850f0a1a1b9c21a893b09ea2c9c54c864e833f2c9437b802f111623cc0cf8721100a201c429419f925a23a4593893b165e09fc3c4802f111600b43ed822909da17dc0cf82bb14621d641e780790cb2061c2a982b50f9a079c27f419f964a1bdc4748b2f125a00b43ed8b2d13f60d5427685f7005e0df44ea88f111de214c3b080450d8602c4419865d0922121c48f84fe82133b14355823d021106460c4846a830f2cbc1aa84ed05f214bc0a7874717461e7c0b4c055045d053e597874708a9032e5978b250f2a032a0a5c973165904ae23b828c82130e8c3f840ab8a0619fa042c0ab0d92269404240c9965a2bc44a58736817b14745924079927602b2017c02d165e24b459485f9060a08dc01780af04ca13ac11988e900bf02bc02f84ed00f220f202fc99f0fb613b41d5896b079d015e24384fe805f2ca4016802f046e376c59785f91b623aec5968f490c622c942dd814f1b360a142bc83ed064625f410b851f0726015c315862d1ed23be4474894113f639fc394845b017a00b45928057165a18ac47489fb12822ca411b8b2f0bf224b45708a2d1236) (q (ReplayFast.packedGroup 6 0x69415c806f154e1e1c4cd825314ed0ac65988b270fb624ec3738341002e0ef2129cd710ab6083418d4167819a0c1432881d481970e0c5964031954e002e77c866b047a0c42003c8a31abe00c41dc8b31000e14140658ccb00160d1444688e90c460c1459780cd02820ea41f385f51bb6337c20f85ed02ce147c79c82530c22352c49d8353034e033459884ed06aa1dbc1e788a1086a1564174814284a70cdc47484431cfe3d2459685bb1d763be43ad866b00de00be59685bb1d763be4276832f11be09c473586ab0f0e08e455382b105dd001e6ed88a31abe00c41dc80070196332c1a283910a3e23a473f83a907ce2234318866f0d2e2cc430c86231b5e3d245978b2d0b7603340a085f50ba63aec77c8cdf071e266c3ad866b005e174c45181411b5e032c665838f133623a473f87871cd6237a017caa7047a0e8c1d282c310721adc27688df0cf23ce42cc89e71a961abc173823912ae0bbc25c828904e205242638700800f36bc4518ddb1abe337c1538725053e19bc1c8851f0772228c597803102820ea41f385f50ba6376c6af8253000e24ec017425399960e3c4cd866304a6337c06681411bb6166410f8d4a84a73ce47a48b2d15e225042dd80cd1d760ea477c8253025219ac03788e91cfe2aac553823d0746279c3578239070212e414482911eb23d6c3b9853f0d1220e435b867907fe1b1c17084fa862b04ec18a403196622cbc3ed80310ca2267c28286190b7a1022018c5d31bb60d944cd8daf165a2bc43a78a990cf6228c3fa81410eea0e3c665887713f61b3c0508ac306fa265c4ea87f700611026597811109da033419088a104e614d43a243ef953613fa1b2c8e91cfe03341d483e70772228c2fa8ebb1bb62cc477c8d5f06ca0c143288b2f1e921f6c0ea8d4b064a0aac37788df1cd6082c3c38697154e0fbc43f851f0b16059a1f7cf3905710d964748e7f07520f9c1dc88a31d76376c77c8d5f1e923ce446f8e6b04161e1c34b8aa7057221fc28f834507210ae67688ebb05722cb21a0c0cd12760d9203bc04307ca015409d807708be0d02188c06f06210fb67688ebb165a1cec34389470bc10316062844e862b010c1f2831487ab18ac594823705c220521e5ccdf028219a21dccb310c562cbc114805d0066106c41680cd05c20b321afcb270e921872120c35f048200d21d4cb2b11bd0a3e75d887f073e0694147439f9d7621fc3c38ebb165a1cec343882f093d0e6e59588de872b0a0c05e4115822a1a421c7ccdf0e4a357c2f683878f821ee453b438393ee11c21bfc517103e217a025c04b164d0dee3928d5f164e352c2fa828314ed0dd611e88c70ea10dbe59480af09da0dba19dc91512220cec207436f836a01fc1f843679336150c05e41b580aa06d2146c76112ce0a32005c00b068b0aa4377429f853e1bba1a1c9fb128227a205ec8f5068500be5968939045200bc05e43438d061e84387433b922a24240e94339845225ba161c3a30585016673f8ed11cd62ca42468db113360d9c02c43178e761a1c7728ee70ef63b644e080d1109a2a9a02cced110721bac39680588193232c37b8b2d01921b3c4fd8af1062e1ce402243319b622ca4246867485870e941614321860a0d1218dc73b06231aac1d189e704720a2425c82ee860f160c30041e7833e25fc0f3430393ce1e0c112828907290bd6503828085db163418385f285d315f41f183da852b18c40d786d3105636c41c387c111fa0a542e842db934226744678ab285a72c9c54c82d285ab1abc148824904060bba169cb270f2e20dc157412b89f204aa165c8f5101504ae3b0812a858f17442a8880a851f01bc1d1828e85871f0c357823905de12e425682908573069403782ac828f366c0a38994856312e411e88b705110ab676c82ad0ea2006c00f83a304e20a3e4f38783051e0a2446442ad9db21d441d189e70d5e08e417784b905120a443be8aef0ee503b600b81a701d90aa6318865711190a7e39282a70fd50a467b18878851f3d84339428b9ec20bb2144cf6110f109d679e86bc84a739d438b42499ed22ada11ccf690e7908967b486b284073da425441f78b521a820f3c69b0d41069622d86a0834716a434e419f8d361a7a0b9c6611075059e560883a828f051c480415f93222c9a088c623022102ae31580aa829b2a741d44147835e1a0208ccb27099a15cc3744095945a1bdc3d287890ffe0f54100875502122be404a4111861a057a084cad915e62b5a073caaf0aa9038e49f83b281bf281454a861281971fd43608852810b1b04429405385b6196a016ca310eb207da003c6c1165a25044fd8b2710ee1b3c578851b1532001c48d84f9023228e4146873502cd001e5968af10a010006016892d165e0004281850f000e23a41aa8229005e0dd40b9402f8a1a1b9c1e780848003001c0008b2f005a17dc0178b2d164a08a41e689fb0b9a046448d80cb165a00040168b2f125a2c94114802f000e0f3449d80bd145a014a065cb270eea1e5c1908743019628b402940cb8392092205ec5f7065a00cc1de841b11c60aec0f9822480f33d6c0b88a410411001e597802d11d21f6c4968355000e143c2818202800f00b45978229000217dc0178b2d079a173403c8a9901be0aec007801701c6001c0d380bd0449001e03c8b2d000224b40168229079a00bc16f893b000e) (ReplayFast.packedGroup 6 0xb8448284fb0c4616fc29a82a280c72c9c59689290782267418580d880af038459781630fb6061c0b38daf000e033406287f90ba60ea402382e71da2015c0a083e701023d246ed86471df2228c6af8a2d15c6237c54a8a9900c623a47358d4d0e3e39fc79c86a90d2e2cb475d8ccb0e0221744a6843311da22341a2858b04e213542578afb15ea0e44135851f03fa270c53b8129133606943c3806f154e1aac76c87510746279c144820305de09247ae87730dd61ad433c8cdf0b31061e02b8a99164d058e46f83a902c6011c02b893f11e60ebc38f800711e223bc40085b914e2038411482e7019a2cbc571811d13162ca453a85bf0d5202cc3ae416380ae2a64593405781c22cbc0c587db0752061c49d86e705ce0334596804711d213b4479835505d204442fb81631652001c114894d15ce020451687f500fa015c05389650e3e1e3436c84d500a6266430c84850ba9015e2768b2f0bee23a4479807f06c2015c0e6817e830f062c0708b2f06aa1f6c1d4800711d223cc0408b2700fb1dd459785f7019a28b44af82e10e7e13d437381870e46266403e83ce8317058c594800711e223bc40088bb1659058e59780e1010a0334070830502c60b9c212878d000e29d42df83a9008e2cbc2fc822911d2237c4798b2d129a2b9c0408a2d023a1cfc059817f13f61e8c20f88230db505fe380885d0db5058e593877501c22cbc2fc8007045223a446f88f3165a2b9c04083a9145a047439f88e10e3e208c216409d90022c9c0238ae3165e02741d5859d0e3e12bc10486c50c5224c452d857105450276597817f0b360c4c04e81de81032cbc0708007075218ac1b9858101562c9c5968ae7145a23a454c808111c21edc38f83f302c6241c0d983550a7a20fc12087db022220b416e890a82c7001c070811d07a9046e1cf819307d9015e1aa84ed00ad03860038b2d145a10aa06cc4230c35027e0bf809e8193089c24e40a18b3a01ee38f820880f309c4398807880bf18ac472876f105900be44587f3005e1bfa027c05b0d1900c65938d4b1101001e02f8b31165e17e40038789046e0ea418280d9164e013c17c893b00620aec3fd87f508c2062420186e704e60d442924031800e0ea402f80d9009e228c5588f391cfe191c1f38697164e107c6a680a100f6337c0a08f490061013e1d480d9164e011c1738d4d165a02844a0807b00be0c14066814119be3d245988b2f0bf2228c0038789046e191c79c8af111d239fc47988df11e223bc1f3841f12761ff434b803105761fd45188461056a062420186e704e602cc1d5859d07621c7c19986d1023500c647788f10ffa237c73588e91cfe2cb42dd8ebb1abe0324532885319960dac3768db1052a03440b8804f10fe00c206cc07b00be0c1459780070f122cc411b80e1031606340c780d90a1e1de40b188f303122a640b984030f4e1b9c3df829c81b303843a080070ff6218c03d80cd00be2cc459785f90f1208dc59683a915e21fd45188461153202cc0c486150e7e09e406c82e108020ff20b9ca310541038602f8b31165e17e40038237165a032e54c8af10e9e19ec455886311e2214c3fe864503b21c4405883fd11890286598805f165e021605783050bf208dc3ed8355064213b4373889b036e189c3a2818505e901ee02f8b31165e08dc31584170066106c1f4405f800e2ca43f9888b00be2c9c37f87f514c9017e0038b29165a2cbc02f836b132d017e1d4800711d224ec066804705ce222c3f98b310fb617dc1aa81110dce017c17c81870e4614bc4758419079e01ec471802f0dfe216c0f085750a6a135c36883a111e6130202fc3a9000e23a449d8b310fb61b9c27685f7019a1e2444589970c8a02c432e823f034e05bc02f818901d9017e27688f308d60dfc1f7402f8df6265a003cb31000e00bc5968af11b622ca46ed83a91146357c66f8141019a0c14392808505ce032c21289410f1a107c02f8b2d1282337c04280470e4a2bc46af85f51532072c46a85ed199627ec2a3891b01421e8c0a588f305f9017e6a6858b0aca23540708386805f0ea4596805f0b76001c5948ebb0772376c77c88a31abe337c0668305054e1c9414f882b0eca147c47486631cfe0f9c20f875b0cd63ce40378f49005d04de066817280bf2cc40038b290bf608dc1d48305015e13ac13d8b2f046623a402f40cb819a0312025ca9f0096032a062cb290bf608dc18280af09d613b40b3827b026e106c0624173860a21ea042cdb116520dec34140318f0e00c2003cb2d04a6250445187f515e20ea40038b27008e0b9c6a685d31bb6357c66f8141019a02146658173133618441c78d710ebe1db46d784050196255c1a984d501a208640e3871f0d9a0f7c54283ac82e73d24066814119be228c6af80071a9a0c941dc8b2d04a6162c35d86ef0b761fd457883a91d76376c77c88ef11be0c447358ccb041605cc28f866310fe19ac4748e7f07ce1e1c553823d07460e9416188390d6e19e418d8daf083e0c1479c802e863705046a685990ab63ce40054311965a1b3c56189ed130a0d0a15cc85f05fe254a070cccb0ebe1db407042b188361322129ced1000e35341928b270ba63aec1dc8ddb16620ea477c88a31abe337c392829f05063ce45978f4911d239fc1f381110fb6059c6d783910cde147c34b82b10c32237c73589c30252)))) (q (q (ReplayFast.packedGroup 6 0x1f844fc89f113f607f466580cd0ada099c2b489930e020de4389887f0f0e018c09e82711e7207dc55383a30b4e3b644f387830512080c17782491eba1dcc41c86e90aea18641794029845223cc59585810126031438f8b270aee250c4d4878d0cbe096c13180290b66026c0be40c5814e2cb2049cb2b164e0ec41d581750126071413140c383be08242b1408f91e601dc302806b09da030c46f8001000e08a459382f1165e0d5459588e90fca1d1c047850b0b62238c51040c3965e0d5444388e8811f08c4000808b0e8e16c4427407d965e13d403f84ff0dce1d1a03bcac5011e01dc17c895e80ef01dc2e3836100d62b1c5628abd165e2a641aa86050c4a01f459583ab0189023e3028b2f06aa01dc2e387b500d62b1c5628abd1532241c03e8b2b07560dcc2c088e912c501f659689f7011d01de5628abd165a01ac5638077120e2a64061807d00ed030e59589f7011f22c44c380c280fb11f4483808f00d60eac5978581018901de3ba80770002001c170822900d62cbc57e8355158a181446f8b2b153223cc474873f018a0eac3a385b1109e022c03e40c591d22cbc1aa88f312c501de3bf88f30002001c1708229165e2bf41aa8ac50c0a237c59580770b2e05ac17c84ed08aa053c286850b0b62213c04584f504e501de012806b165e2bf4302858108fa140c1b08189165a00dc2768b2f0002115403b8160818715c4530406b80d60b84000406b8002001c5978afd06aa181403585cb018501ae276806a818716cc038806509da119205fc195032e052a059c1fb08a100c66af8030815319ac11e806f07461aac4f38239051212e4177409589da35c46b9889d042a086c25383ff105102060fe8a8d13e2155a031c7871da2046a02bc2ff10d9012e42f80a505fe12ea017caab060e28ec5534007800e00bc3168b2d009500be01780070e662cac46f402f91be2cc40318b31005e247437c402f800e00bc16781ab034e0cfc02b406396521fe45098b2c80af001c06d8b2b06e212f42f5402f805e015c003806316621ccc1cd405780ae2cc45958733000d015e0178ae300ad018e1758b2c80af2cac0038371097a2c9c3a482e3033206540c9877501b616d454c82d305c21c7c1af804910ba0ed2017c007005e1ccc1cd402f805e24e4596402f964e2cbc59480630102001c01780568103001c5988413046e0fd4160874f0afe2cb2017c02f00c7001c5958733165a012a02bcb2906aa0f72025cb31145a10aa017cb27165a2b9c0254007800e015c3ff83a9165e018c1738047004a2cb4573894d127602541aa84ed0ed628b44748a1311be1f6c04e8b290a3a02a405986d1005e00842438401096900be1d488a300ae001c03182e7004a011c5968081012a2b9c59787ff129a1dac51688e91426237c49d87db0dce0d5404e8b290a3a13b405480b3098e1b442698f391df23aec1f386471cfe1a5c7688e6b1abe332c1a283910ba605046d7838f0ba2270c09481a500de00bc6a6888b02223d240a483ab0d5608bc02a88d305261cec00283a313ce0a2414582ef04923d743b988391db22a9c3c38ad30796085405a8363108e07c2059c0470e02217408384ed165e0d541d58293045e044c47980c3076d02a60178b2f0dce1e243a38943132e024c32281a70d29027642b86510b86283a04ac063075224ec0038057165a009459787ff142604745948305046e025404e85c70dce193405480f30269027604a86d10752001c08e8b2900ae1e24596894d15ce1ffc3d6806305ce011c0408a2d083e284c11b8b2f1316237c4748025016602743ff8ae7145a262c474894d10c605ac3a7825705f223cc06580f70db60e2c447409d91e623c4477809d0006007444f84010776101c0f48a64813b28b459782930db60d2c4a1809c812b001c02b8b2d0ffe284c08e8b29046e25345738a2d165e262c1d4806305ce011c040809511be23a449d8025017e171c11086e6817f21743c48b2f01660eac479885502fd020659787ff0156284a031c00700ae2c9c431806310b61bf437d83270c3e2cb457380be80c7015c5938771165e001c5948063046e17e4596808102d62a64065829d0f4e11e2040cb2f164e018c594800700ae23a448e841f0bf208dc18280cd10c61dc43ff83a90a120dcc2c0804f08a602cc36d83ff0756015418a813507ae1f64054882d0c96275a031c00700ae247437c4057800e03840668063075224ec06c80dd165e1f6c37384ed06aa17dc0628057165a25343688081145a23a44798997029e1b1417c84cb12be222206ec5c30b9620741e740d9821224fc00380570da20ea4031893b05ce2cb44a680cd165e038451688df023a2a6459482370bf20c1453a84250b8616fc3c681a711e623c44778801117203745978b290bf22cb40c483c715be09cc06c809c81bb1954429841f0566037404e4109800e23c4477880101c208a447988e90752018c49d82e7165a2b9c0668081165e28b408e88b913162ca41828a75084a170c2df878d034e02cc39f81090caa18ec1e3860c8213214c20f82b3075609cc4b180d981761702031cb2715322c9c003808111d2018c597835501c21f6c1d488f300f9018e1d48057165a2c9c0a68775000e253457386d109a603340408b2f01c228b408e8a990eaa257c3a788f1165223bc5578801021222e403186c51262) (q (ReplayFast.packedGroup 6 0x18e2034c5df0bb6053200bc01111e617d4593801700d223a459685f50576227415e8219075602ea034c0c501a1005e2fa8b2711d223cc00882bb165a005c15e821901420ccc471803504e5005e00b80990bea2c9c16f80070452004451882bb165a08546b98d71094e1d7c3b680d1055e01ac4578069165a22bc0108229000e17d459382df13f2040c47f815300e6177c2ed8a6703420024040406982c212240bb840504d20ce413180730bbe176c034814d13de240c06b865c817725041a48951164e24ec4b186a504e60ccc0f740a1913a0af42fa88a700ea1b6c59740178bea2c9c16f800704522cb43af876d014217d459388f311be00445188785008e2cb46b98d710fc61fa444e82bd04320eac00b8aeb15d200fc25a8a85081616e455782b4802f227447482bd075608642fa8b27000e08a447988df165a35c400b889d11d20af41d582190bea2c9c47988df002228c43c28047165a27f42dc83b712860e1200bc4af002e1c7c26384d300ea16741a489ab0342073c2ed84b7092d028606882af012222bc03583c10c6e040c134807280d708a400382df09ce03344bb403f8f0a0aec59385ef155e0ad42ce833311c610c2008cf39165e04744788b2d0336214c47788df11e623a42fa8b27042a1d7c3b680a113f61b0c56189e909e200fc0088405039900fe0e6803f098e134c07e806b09ce176c1e085dd00fe2a32035c5f5164e238c4798229000e220c218403f8bee2cb427883550ebe1db4250806b0bea2c9c47189fb0452001c16f8d731ae21f8c3f4801709ce1d4c032803f04da09bc2b180f101ea228449d84310c661b9c116403f964e220c12d8065007e09ca050c8f1165a214c46f88f30bea2c9c023889d114e028405d80c913fa282404885f5164e011c16f85a281930474596819b0bea2c9c3af876d13d213c4008840510661afc066895701a102ee05088ef11e22cb42fa8b271ae635c405d80251276255c37382730ac6075c1468b2881773aec05088f1165a066c42988e91cfe237c0848e6b0ab623a41f38e7f000e366c49a835b19960aa43458ddb0a3e270c09485f5164e238c6a6858b023a3be401d876d0ebe2cb424f82df1ae635c466f8141019a24ec4ab80c902be158c59487870daa2a9c406814a80e701cc47f826309ce2292056c5f5164e12bc1e0871f151a01d403f40178bea2c9c25783c10e3e0e745464011802e004405683cf0666196410c40a191e22cb40cd885311de23cc47485f5164e1d7c3b6889d114e273c07488ab03b612d44ab840504321b6c1a5848100ea13b423283331536049c0ea40498dce08a459685f5164e08546b98d71094e25344a88941068e08642ac82f70cb2177c0a6403b965a00ec1148b31129a054201dc5f5164e00ec59780ab1656237a01dcb2d0076119c5968591129a23ac02e8b2e80772cb40508b31045218ac01d895100ba2cba01dc03b16562cb405089f70bea2c9c05d88b105be1d7c3b680cd0bd21b1c10480d100922a5c12a40bb966218ac114860509ce148c320851303620f3a050c029165200ec5958b2d0bea2c9c6b98d7113ee253420f8563130d00ee2fa8b27035a2cb416f876d113a229c2b7804702360dcc1948b2f015616045988a2d15c225340148b2902c60284370871d11b212cc38f8a8d0122296c50f82690b0e135401d80d3098a141c05d40a1965a25342fa8b27035a2b842b78a2d008e0ca40b585f5164e2cb457083730ade35cc6b8802107be02842b1416b951a058205dc0bb0a55058e5968373129a17d459381ad15c215bc516804706521d7c3b689fd02c20abc54683df01410586457892514b502864a68987014105461148151166100fe0e7803e80cf0004597815300ce12ac1e44151845608740a88606827f2cec4a983f9027d05460148b28829f0b8421c414d89b60912017cd9b005d052e7a480a8829320243d6413d869a0412017caa7067600ba08ec00109ca237c59583710bfd02d647a80b4821b2cac46f40db965217e4142404980921c540864013965212346d88d9b054e0c8c10b80da801f06fc00780130c56192208dcb270ade1b7a014ca2d17d200a40bd8b2c82270244079825e812724fc54b8a99106a024a084cb2b1cd60f9c1058696820f0cf41f5829a81ef06746af85f5072903ce03485e481c313b419a885f0525037606682c481b706743b340d98042007479c82710605032e15e815302a103160668956816b366c2e885951015029e6cd82a706461c943458d5f164e352c2fa82830595023e33a86850ba6366c1914077819e0b12035c9b3136a02d2031c50d06ed00a646f8b2b000200a43998ef8805323cc59583e7165e023c2c08afd0b1e23a473f80011cd6082c34b84ed1abe16342be80071b3601dc6a6832506462c9c0358abd158e3b447a48cdf033a0a0c34580290da2131c2698b2d1d7603ac053871f0732082421d80d100aa3ce447a82710ba2270c09481f700de1aac59583e71cd600041788ed11e922cbc0428daf15760c5c56983a30f0e279c55382891db2080c17782491eba1dcc41c86e911a6083414b8056805300040038d9b00ee3534192832319be06743458afd02822cac1f38ac5165e023c2c0858f11d239fc735820b0d2e2c9c02384ed1abe16342be82f100d62af45638ed11e922bec57a860500522cb475d80a70e3e) (ReplayFast.packedGroup 6 0x19da033c003145a2cb45708095021a2ca400988c105f22cbc286838c802723cc0018a2d002e05dc593800105e2019c596894d15c2004c56b8029165201c4516801702ee2c9c01d800105e2019c17c8b2d129a01d438f8ae100262b5c46f80291652088c3ee80470f1a0a1c0ef8125165e163406d85e313fa131c269831e80e322541a987890e7d019e59788e911e6000401d8b2705e2005c0bb8b2d129a2b84516801315ae00a459482230fba18140da86e2809b2cbc1aa84ed137a01f2009c8df0025011630c80888027019c594822b00022c9c17880cd060a01c459685bb000203340338b29045600ec59382f1002e05dc5968ae1129a004c4fd86a706a6141405081a70b5e171408088f7063210d41db401387ce00ec6cd80671b62353466f819d0e4e39ac00180010416004c2b08141023a3be40048b29091a2c9c75d8b2d1e72332c2e4866715a621fc335806f11d223c44778e7f088e1e1c6ed8495154e01646af8375009a0e8c13a8933008901c603880af0bf6023409a809d06920ffa033cb2d15c228b404a4017965a005c5168ae1012901167a48072807f157c5934017802e1e24056401780ce24fc0008b2d145a2b845648b2b01762c9c02380ad00760b845948223002e253447988f111de00942dc83b1088e0f941f083e3007e210425185df0bb612ac1f8827d016206243c7893114ca011409e4067965a02ec4a68ae1145a296438f80750a9200045648b2b164e011c056803b05c22ca4111801711e6009442083b710460ebc43383df007e15d425185b10bb6027c033810e817702b45948223002e000c5968a2d15c22b245958001153216d4126877f0e3e23cc39f8823108210b4597409f965e25ec3bb809f0c4902b65948b2f0bf2088c00b8003015a033400040ad817e23cc01d8b2d145a2b845648b2b014200040238017017600045958047076e219c1d783e1007e15d405640bf965a28b45708ac9165600045938a990b6a1dd4474871f0e7e23cc411842c81770ec438f85a4814300041f083e3007e16bc2ef80a0815b16bc050c5db095610a202ccb2b07ce39fc7358b29091a266c3c38aa71b361f1c02c86790b762c0200bc0030002005c5168b2d15c2025459483530f1a14142db830511d223cc1148ac9165602b45168b2d15c20254594803b0002005c28285c3044216bc3118305019a23a447982e104522b2459584d3098e27f44a6803f03aa028459740ad964e2a6439f836e814317041a8871f12c61f842be831c812b00a448688ec802f23c44778447002e216437d89310312025200bcb2d129a005c5948ae111e223bc42088e9125e23cc0008a2d15922cac25e8b5113fa27a42788b290c4e107c1148b2d15922cac5978085085a036c3c4898112ca0eac5228ac914b6152438f80e2812b2cb44a6801704520ada040ca99145a1cfc461407b8db6007600c801d09fd01ce35682d480072cb40018b2e807f088c1f283df007d01c606982b08077001c000400380e201cc001800109da23a401d407391be2caa038cb2701560b92001c50315321604001800115c2214c28883bf0e3e11e40d9805e80070d542fb807b0c56140c54c8ae10b0223cc1148a2d11d201cc41f8b2905da000c4a680010dae01c43298811117d000e04a81b30e3e094444c8081055e000c216409596520acc41687bb0ad6159c4b68264810329ac483407b91be2caa039c90d117500ee1b9803b0bee0d542c0800705c208a428180490e3616cc08987e480e31bec45f406b8276224a032cb270bea357c6a580651bb61bdc66f8ccb028209da032cb271a96337c07b402f8f0e00ba024cb2f120e11f401d85f706aa07d201fc4a305e21084063403b8b02212a00bcae100520522008ccdf028206ba004c00100122cc401d8935000e366c1ad876d0ebe2cb424f85f51a9a0c946b98d710fc61fa45708a2d00223be44a688df127223a447888ef08ce2cac7358b291b62085c73f816d091a0f9c0848ddb0a3e270c00b84050b16048457c8f490d76102c393899b0f0e23ec0cf8b2b07ce2cc4570876d0ebe127c2fa8b271d76122455388af047a2a341d183a501b1005e5968007007600245988a2d0022237c49c8b2911d2253449a876d0ebe127c2ad8ef9091a23bc57088f102da376c73f8e6b1b360d6c10b851f13862cac1f38e7f02123b440d18db11cd6366c1548f490e4e266c3c388fb0e760e8c1d28f39060500464e8800916622cb44a68009165a2cc45168ae1000e17d45938d731ae20304594801111622a5c4d4887d0ac60822008cb2d001223cc5988ae1165612f40088b2b0bea2c9c6b98d7100420f7c2b1807b076d0046596800901822ca45988a2d15c2001c2fa8b2704322a3443e817702c100260048b2b11bd00263b785f5164e011c08e8b2d05be35cc6b887e30fd21d7c3b688f311be004400b89fb0012004447982bb0bea2c9c49d827300922cba004c009080a00fc06e8a850c121c1c5758ae9081a11ca01fc5f5164e1db46b98d710ac602fa004cb2d13f600ec518878511d217d459382df1ae635c43f187e9113a13b401f84ed13f617d45938d731ae21f8c3f4875f0eda139c2ef85db015a1b2c38c80d1055e037c01088af0aae0b6459e8009012900fe01f8229000e0194038846506aa2cba01fc2190ac60eac03f86cb00ea1cfc38f8a95007e))) (q (q (ReplayFast.packedGroup 6 0x39ac0848b2f1e92253c40386d50b1e21bc0b8845719be3ce46af80a71da2222c390875719960402052c01700022d6404c82f9011e01dc0098b2d008e029459788df11de23c43b080b1127e2a641d883ab07860f140ba81df042204943ac8a6510a6066c4378533007e1eac34a40b18f1223bc03b88f10ec22cbc445808f11d2005c0098b2d0002149c544818d0df6253c299850f10de02c43df84ed036e03b40c4817908d60fba052c58f165d025e08e8016811f005c3b7800081131b9c4d6407780ee2ca4087800080fb147c054407791e62cbc47484ed0039018e596851f138604a4018806f012d00160098001000a0a4a018c66b12fe07da013c06f165a0dd41d189e7018206d41384013802e004c597401f9a9618fa009c59f003200040098b29021d004e03b8b2700fe004c00082e1165a007c4fd82c912a9007e08e801f09e201dc5938b2d13d223bc478894f01e1007e00982c900ee2c9c05f800105c201b4596865912aa23bc07f88f101e1004e0098077164e2a643bf80010ede1ac44748355003e116403e80270a1a1b9c39f843509e9007e04280139b5e004c01888e91e92120c03b8d4b064a2c9c05f8d9b0646110477c8ed11e721dec00f8019165a000473f827f07ce0aac75d872711be17447358109138606e4094806f025e027c1d18aa713ce1e1c060899b149a08144138956806317dc20986708027000403184ed019a120c6d780771a960c9401d8d9b064611040478b2919be067406983930e4e2cb44a08ef9014a000409c8f39164e1dfc3bd82bd01f604cc098803100c20c3c4748ad30f363d2446f82e11cfe110c25f8e6b12aa3aec00980a880c71dbc06780890826139403140d380ee352c19286d3090636bc3f3803b0ed2174203bc00111be2cac02382f101a612f403b4097813e03e404b40f784b22e3413140d391be2cac07b810d01a623ac09a8b2e81a7237c09d810301a62cba09ac4ed0cb1040e597800105e202445958047165a040c1cb89e909e20d64479810d01ee0d541748025026904ee46f8b2b00020bc41cb80f70122011c5968a31165e17dc478819b021a040c1ac89e911e613c41aa82e9019a04d6022811700950436000804705e2043425e8076825f3b44469873a81df23ec0f340a98f0e2a9c3ad80a881cb0a4c07788d1034623ec072412b96520c1409b88da824b1e2444587cc8137357c5968d4b0b16337c3928d9b0002019407e80bd1996376c43581f3100a138a02dcb2b007e2c9c11482e10ede13b406687bf04e60dfc1a7812502ea016c0ef87cd0f96083c04d830f12b6018424b8623028604ba092cb2b07560f641d9805502470ccc149412184e222f4048829904b9046e0d2897f0cd5045e18686230be213ca089c1411bb6031424a8994821f0014033410d85e2011c00c802101220e5c07b8b2d1282040c03388ef11e227a45948a1d021a2cbc3c48849015600944aa81f310e21c644308a3105b62a12086c04701b9040e36889fb0b4503e65948db10c1d03960378074815f366c0e984a30cd901fe37e86fb11de03c203ac4750181016e0ba8492800b23a403f88df16560f7c4798b2d002e0d2400284ed07b60f6405788df1656005c1a4894100ea0ccc07c876f00b624ac13940af869217ec057885708ca23ac15f409595a6002455d400580fe237c479810d0efe0d2400b85fb11be2cac1ef822314f22cbc00285db0bbe13b44b180af07b20ba42c6814302162cec4b68301104a06441404005802e143c0728b2f11e213e41598a3114f2237c4778b2d0a1e025420c822301021dfc1a485fb16560f7c00284ed12c60f64174815d00c2016c1398103030a21cc08b80f90a721f242ce8797028a038c0b2813e821b0d2459583df15321dfc39f89628217131c23d407f91be2cac479810b09da01fa085c581165d040e287874480cf019c597410181fa02ea033c8e9002e17e4251822306aa02bc4798025060a269c07040178202005c03388528203284c59640fd99be050413340f7965a284c00b806710a5012e02580008143059c0004085965e02140004003800602841124059817e016207ac10b164903c61fb812a81c722ac14640df82ae000200ec01b0039037617080dc80d701ac59240d791822cc2069c5f710422cc2013c415004d015e1708056811f023c19840d1800e366c3188322816b366c05a40c98d16091c27740c79a9603da062cd5f1086051a060c6ab01420a24001c00305dd001e0038000817f001c00040038246000c25c402980522cc2054c0030151002e001800a8177000c14740ad80060b0a050c0030471027e00182ac813b000c10f4033800600ca02ec00300b902560018436811b000c17b408980060722040c00311cd01f6001815a80e7000c1964071888a2cc2034c0030301019e4088b30806b25345984027945a2cc200bc80f1661004e59689fb104e04b2001c00105c2000c000803b002e05dc4748229145a2cb4570809516521f74086801311e62cbc2fc88c105f2009c28583510e8e0eac4b14027821a004c00b87430002214c159806704e600d4001810d0026230417c8775165e009c00188e9045228b45968ae1012a2ca40868013010201a41f283df05f614c2034c00311d208a45168b2d15c2025459488f3021a004c00b8177007600041aa808107a20f941f183df00d2) (ReplayFast.packedGroup 6 0x16f46d78053061e0f3c13081d102de06240158775045e0154235812705260d5c297402b823a00ec6cd835b165a3b4477c8d4d02320c940dc853b00de1a2c393851f138604a439d809f07462a9c4f387870182266c28a817080472c9c6a5832505561a2c28f89c30252046c037809f154e1e1c2c580bc803f23a400d88df16560acc597801f0a1e14343738435165e0d5400084f50f7e047a00fc4ed004e08a40468b2f0bee01cc31186190002007c2be81590036237c73f8109001a2cac1f38e6b06aa3ce47a48ddb08da267c6d78cdf1d76047401d8d9b1abe0d6c0c68b2d1da23be4392868b0e4e147c4e18129023601bc04f8aa70f0e03144cd8ccb01d611fc0e6401f965e17dc46f8b2b06aa0d842d0801f165e13b432c401f875613b43cf805507a5003600d88df16560acc59780270bee000417081830b1e003442886e7046a07e40ff80cd0849006e4788b2f06aa13e447488f310a60aec3c2801b1532259400f84f5079d007e59784f911d223cc429801b15321e144b288df165617dc27686590099006e27687850576237c597801b05f21cfc4a1858f0002009c6ed8f49023a3ce45958e6b1cfe04243c28b271a9a0c94446803b1b360c8c345804707ce3b4477c8ebb00c61d6402d401b964e2cbc01383550bee007c11480010076008c20d841911c6248c03685bd0035008e597865911be2cac59785f711e6013200fc01f1a9a2c9c08e802b1e723d24596802701a200246ed80011da200ec6cd8ef90046337c0428495033a36bc46f8d5f0d16091c73582831d76147c2b080bd10fe046c037809f060e1cb43d7807480472cbc1aa801f164e17dc074802700460d542fb80010e0e1c342768135090e20c2011c0231656237a011c001010e08a4170803b12ee00bc20c85ad06d1007e5978207003e186401686f50de2008a016c11d005623a427680e9000200c4187885f004e376c01d8d9b01a2337c392868b0a3e032459783551cfe3ce47a48ed11df2332c08988f311be137c19a8e6b04e200b2018c0271bb6047401d8d9b01d2034466f87250d16147c01588e90192007c30c8085165213b473f8775165e3ce42fb8f49165a00047688ef90352008c0f581dd0cca332c08988f311be2cac7358957003a013413882f90eae02ea017c643120500b63c380e505c602ea011c02b11d22cbc08b84ed06aa2a643ba85f701d213e446f873f11e62cac02682e90095007e6af811d007600043b7802b165e23a473f8f391e922cb4013822901d203441708ddb1da2366c77c82cd006624144718ebb165236bc6a58065003e1c9c38480c90a3e1d6c08d806f013e00ec66f82830046237c735402b804e08a4074800105c218ac16681bf03820f3c02e8b2e804f00145978027164e237c0558b2a804f13b4015888b000a13843b88027165e00ec5968037005e00041708229005a0dcc2c083550bee140c2c287d50fa2241c024801b00da0af404880f315320f34157881b047500be48c89170f89009e01680e90dee255c3b884ed000a00ac445802d06e613845978503005e009c1d5848b156211aa017c4ed000a0dcc1aa85810bee140c00d402d9656237a015cb29000a23a40284027965e17dc38d402586ea2cb2011cd9b0e4e0d9c017401b8c4a1d1c08a83da80071abc14880028027031c5934005800a2cac46f4005802e00ec6cd8013165a000403b88e91cfe0f9c00280251abe0d6c5978f491e7223cc00d86f700fe332c66f88df164e353444685ed028200f473581090d160b1c75d89c3025200c40118e6b00020f9c73f889d01fa1e1c5538027023a3be2011c4ed00f5006e00b80251e723d246af8077111623a41f38e7f00262cb400088df11de23c47358109023a3be4015801b0046243c1388ebb005a16ec446803b1b360d6c345800119be019c6d787270ba202a404a85ed0506332c47c8d4c805b005c4798b2f000a23a400985f7009900ae47488f3165e001400983ab06aa258a012cb2f11d209fa002c8f3012e0be447483e71cfe01dc00b803b00262cb400080a7000a0be40478077002e00ec0098b2d00020bc4023878911162cbc47788f10ec200944fd86f711f208a41ae80450e3202c449f8093007e131c015802d02ee0fec13181df0bb602dc2ee402b833602fa012c077014a222c474878905f223bc4788025165e16340008047002e00ec1788005012e023c0098b2d020a112c4fe84c709a600ac47888ef00020bc400986fb00fe29944ed8527005a1d6449f817714a2294c061812480572124114802b005a05dc1fd82630bb602e42ee402b8336038c4f484f100561e4c3e4806108760eac0de817501ed00ae17c857b074e0e6421d806100561f242b181df03c605d409188e2814f2c9c6a58173064a237c53288531cd60424597894f100e1b542c7817108ae357c155888b0e422b3c665858b016a3aec4e1803b08ae357c79c80011e923be45968129006201bc06089e707460dd455380fd0f0d02962c78b2e800b00142c78b2e800b000405380a5165a27f40238b5901320be403b8013016224fc54c88ef11e200140008017165e023c596894f007e02fa002c853005a1d640bb8a5114a604940ef89b1082208442b18005048602ca05fc7bf0029029e00080170076026404b8ef905f223a473f807700262cb45938d4b0efe05cc46f8a6510a6)) (q (ReplayFast.packedGroup 6 0x1814479821d01aa04dc01c8353050a282447140058026000473f81091bb6001c6cd858f1abe0d6c10b851f000a046c79c800905f200746a683250a7603e43c880250b4e39ac3c389c31e922cac1f3821d002a0e8c7ac80190a3204aa00bc00f0b022cba007c8e900262cb400780170036004c00088df1656007c20f83aa803f23cc4d18b2e8037004c597821d0509003600d800c802b2cb447d80ef154e01bc01283a30029004e596800f165100360068012802f180c59740038006005a00ec00301ad006e00180288033000c06c401580060c0a009c0030c0d00460018466801f000c49c400d800601c2005c035000700040668b2f0452000c31588df1656013c3b784c30102176c1b9800d00ba00cc088858100d21164416800f05ae1362002ce7f0035000e75d80110002033446f8b2b00062c9c02282e1165e0f9c08b800b023a3ce477c80051bb600340018b270002125444680090076366c6a68b2d1abe162c05e85bb11be39ac19283230d16147c10586631d7600447a4894113f6028c0548e7f11d1002e0058f591eb614dc01582710a7a254c1098314801704740028ddb001a000c5938001092a2234004803b1b3635345968d5f0b1602f446f8e6b064a0c8c345851f10fe082c3318f391e9216ec005848f060d004646f8e6b16560004105811d000a376c01d8d9b000635341928323001a2c9c24a888d0d16147c0048b2d1abe162c05e8663019a011c0228b2f1e720b847a485bb0032008404882c5098e3aec43f81170022120c00c8001023a00140668f39045200246ed803b1b36045c20f8daf1576278c183800b024222f412580530386015a008c0f7015e0a6418388bd0015000e0028229165e000446f8b2b001a009c0088f591eb614fc2a08003083a0c240a781ed03f20c543de827101ce007c4ab4003802204740028ebb000623a401380d111be000473f810916560f9c30c862305c200247a48b2f1bb62cb4735803b1b363be46af888d0d16147c00d811b002a237c000800311d2009c0088b2b0c46011c00940159a96162c47a80bd0f0e2a9c01280ad00b2004c0118b510055004e7ac8b2f1eb6150446f8b2b09da0d540098f5b165e3d6429e8537001a2cb44a0800111be2cac4fd80a305720372009c95704e20eac0b44011823a001475d800311d2009c06888df000239fc0848b2b07ce18643118b2f1e723d246ed800d165a16ec735803b1b363be466f88f311ae2234345851f0152004c08e800511d239fc46f8ebb1bb600ec6cd822901a2003459685bb165e3d24008894111e6235c446868b0a3e3be479c8001021239ac59583e7015227ec170890f01b6008c4cd893b0e4e36bc1a984d1034e026404580148027004c276835512760ba400e802d0ede1b9c18281d701c20f3c044402d9b5e1c9c4cd82a5020e03ac0e988450215004675d88e901a2237c0008e7f02122cac1f38f391e92003459685bb1cd6332c08e80051bb6000401d8d9b1df2337c00881130d1601f2015cf591eb61a2429f80f50196055406f4027819a0002001c001019a000400282291bb600ec6cd80d103ca2234345851f00061414594809d0045000e46f8b2b0002001475d80030086011c282811d000a376c01d8d9b04520344006800103ca2234345851f11be39ac0048d5f165a352c2c580bd10fe082c2b082e105a20c3c3ba8f391e9216ec5948daf0f66009c3498a93149a278c183800a804f04740028ddb001a00ec000822903ca22340048d9b1abe2cb46a5858b017a237c7358b2b04160344345851f0ac23ce47a485bb1df239fc1f380a912ae09c2011c8df165623a41f38e7f023a00340738b2d1cd6000410585611d763ce40048f490b7600ec77c809b0152007e596811d071227ec3ba800d12820004096854d0e1621d4100863c800700040028ebb000614140154003800a000411481e5111a008c46f8b2b023a001475d802712ae00040a08daf1652332c735820b1bb600ec6cd822901a200340f2888d0d16147c2b082e105a20c3c6af877515322cbc79c8f49165a25042dd887f19be06ec00185cf0d261e6400f8405001612d4183809913c6020c0208a92805700040028b2d13fa003411481e5111a1dd47a48b2f0b76237c6d78b29023a0014114800105c20b4466f885d199639ac595820b1bb600ec6cd80d10d16147c2b0830f03ca3ce40a0806b022606ec138887f0006002c349893d060d000e7358b2b0002082c08e80051bb600ec6cd80d10d16147c2b08f391df239fc00183e70152065c0b84027800200142824003823a3ce477c8b2d1cd62cac000820b000a376c01d8d9b04520344345851f0ac239fc00d811b00de0f9c0f28b291b5e008c3c380a9154e3d647ad80250a7e0e8c19589e700061dcc1b680330cf2278c3d9876f0681008e01d8d9b199608a40f28d5f0012376c2f680bc803f3d6c51f807880372cac735824e801b00040138229001a18ac597803300bd003600d88df1656063459783550bee000427680cd001a255c24381cc801b2cb408e88df0002009c4748e7f02123aec01d8d9b001a357c1ad8b2b07ce39ac79c8f490012376c7688ef90046009c597811700020334276801b11be23a473f8109003e3aec20c800d1abe2cac1f38e6b05660d5479c85f71e9208a417080091bb600ec02283690142238c0ea893b0b5a) (ReplayFast.packedGroup 1 0x800b1659000600b88e911be23bc4788ebb165a003c001800d165e001477c800100262cac25e8b2d05f2007459380470022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008000800000080004000000000000010009080000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008000800000080004000000000000010009080000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008000800000080004000000000000010009080000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 79, 84, 87, 100, 158, 175, 203, 219, 229, 230, 235, 250] 0x400086008000800000080004000000000000010009080000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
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
