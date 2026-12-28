import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1408d0)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xb613c2684b) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1fa1f43685d) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1822e45b899)) (.fork (leaf 0xde1b435863) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a25449885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1822c454891)) (.fork (leaf 0xee17c2b853) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0x15224444885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21d432855) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x150e9a28c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xe214427849) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1b634c49853)) (.fork (leaf 0x2022043c841) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1c43786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10f1ed)) (.fork (leaf 0x1422644a819) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x15687c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023f47687d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 45 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x103103) (leaf 0x145683286)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xda1342280d) (leaf 0xf3))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233464851)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe21b43284d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x152874)) (leaf 0x16a2cc51893)) (.fork (leaf 0xf61742d853) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13623c4688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c23045089d) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x15b6af55c)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1a615429813) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae34c63897)) (.fork (leaf 0x18a29446885) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822fc5c841)) (.fork (leaf 0x1021c437831) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc74871)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b9)) (leaf 0x16e2cc53897)) (.fork (leaf 0x1c61ac33863) (leaf 0x119802))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1622444788d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1a2334658c5)) (.fork (leaf 0x102a03) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fe3dc778df)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 1 (by decide)),(inc h 42 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [34, 54, 6] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 48 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13f6774ec)) (leaf 0x1622a452829)) (.fork (leaf 0x19616c2784b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x620a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2744a885) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1706d95b0)) (leaf 0x1101b1)) (.fork (leaf 0xb215424819) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a448889) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19231442845)) (.fork (leaf 0xfe1e43b857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x148860)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14621441803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1de1c43784f) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x18c711620)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x10e18d) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16a2a452885) (leaf 0x12fe584ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 40 7 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨(up h 37 [39, 45, 101] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 54 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 62 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14585a)) (leaf 0x1762b45588b)) (.fork (leaf 0xa213c2380f) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e238468851)) (.fork (leaf 0x1021fc3c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1548f8)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a23445885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1021e43b875) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1626bd296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xea1742a853) (leaf 0x620b414825))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a899)) (.fork (leaf 0x14e23c44887) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045c841)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1da344668c5)) (.fork (leaf 0x1fa2043e86d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13be70280)) (leaf 0x1622a453829)) (.fork (leaf 0x19616c2684b) (leaf 0x42004))) (.fork (.fork (leaf 0x107127) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1722d454899)) (.fork (leaf 0xde1ac3184b) (leaf 0x11b886))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x1e22c454831)) (.fork (leaf 0xf21642b849) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1922a444885) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32462885)) (.fork (leaf 0xea1942a835) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x153ea028e)) (leaf 0x1622b45582d)) (.fork (leaf 0xe214426811) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea354698c5)) (.fork (leaf 0x14622c42883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1de1c437867) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x15787e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x108133) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b446885) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 39 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨(up h 37 [38, 45, 101] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(bitC h 18 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 46 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1448d8)) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234464891)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1da1f43886d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1722d4598a5)) (.fork (leaf 0xbe16c2981b) (leaf 0x19231444885))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ce32463847)) (.fork (leaf 0x105177) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10f1fb)) (.fork (leaf 0x1c230450891) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15eeb6294)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xba1642a853) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b899)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045f841)) (.fork (leaf 0x1e220438831) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b474871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xda19431825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a626c4a893) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1da334658c5)) (.fork (leaf 0x1fa2043e87b) (leaf 0x12681c))) (.fork (.fork (leaf 0x104147) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14267d284)) (leaf 0x1622a444829)) (.fork (leaf 0xba14426845) (leaf 0x64048))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e2384688cf)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1b43584d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2d44a885) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x173ee05be)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b216424819) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xf21dc33837) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822844e899) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1576a754c)) (leaf 0x1da2b45288d)) (.fork (leaf 0x107151) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c698c7)) (.fork (leaf 0x18a25442883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101bf)) (.fork (leaf 0x10716f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x13a26c4981b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x18ff1862e)) (leaf 0x1722dc53897)) (.fork (leaf 0x10aa13) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea394718c5)) (.fork (leaf 0x11718d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2b452885) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 41 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 55 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 47 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14d69328a)) (leaf 0x1762bc558a3)) (.fork (leaf 0xde13c2380f) (leaf 0x5209404805))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469853)) (.fork (leaf 0x1021f43c871) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422644b895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15587a)) (leaf 0x1722d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1d234464849)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x14d86a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c236464859)) (.fork (leaf 0x15222443885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfa1e43a865) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee19c31847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a3144684d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 44 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13ae6e280)) (leaf 0x1622a453889)) (.fork (leaf 0xd616c2684b) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1822e45a8a9)) (.fork (leaf 0xda1ac3182b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1111e9)) (.fork (leaf 0x16a25449885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x1822c454831)) (.fork (leaf 0xae14c23817) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6989b)) (.fork (leaf 0x19226444885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d42a835) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1478de)) (leaf 0x1622b45588d)) (.fork (leaf 0xa213424811) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14621c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1161ed)) (.fork (leaf 0x1b22644a819) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x188f0a2ac)) (leaf 0x16a2944a835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a27446885) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x360680c918c31044048)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15229451885) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 39 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 40 [38, 36, 8] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x146685286)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7f07e))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c234466851)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1c43684d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e2644b887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x17a6ed2a4)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19623c4688b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae32463847)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x18220420821) (leaf 0x10d1fb)) (.fork (leaf 0x1c22844e821) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x14a8e4)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1a615c29813) (leaf 0x14226410819))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822fc58841)) (.fork (leaf 0x1e22043886d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1e23bc58871)) (.fork (leaf 0x17626c4981b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bd)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0xb0559232))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c718a7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a23346588d)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15229c51887) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 42 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1428d4)) (leaf 0x1d22a452829)) (.fork (leaf 0xba1442684b) (leaf 0x43))) (.fork (.fork (leaf 0x1520c414825) (leaf 0x1c2344678cd)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21b43584d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a25442815) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1736df2a0)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf216424819) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca33462885)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x156ea6290)) (leaf 0x1622b44682d)) (.fork (leaf 0x104151) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x12a23442883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc458123c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a26c4988b) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x158900)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11318d) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2a452825) (leaf 0x1306594b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨(up h 38 [37, 40, 46] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x14c69128a)) (leaf 0x1762b45582b)) (.fork (leaf 0xde1442780f) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1151d1)) (.fork (leaf 0x1021fc38841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b47286d)) (.fork (leaf 0x16e25c43817) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x181efc2a8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xba16c2681d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c2364688a1)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b232462889)) (.fork (leaf 0x1021e43b859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1656c3298)) (leaf 0x1822c4568a9)) (.fork (leaf 0xaa14c22815) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464899)) (.fork (leaf 0x14e23c43883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1822c450841)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e234458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde19c31847) (leaf 0x11a884))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3446684d)) (.fork (leaf 0x1fa2043e83d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19214424809) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15229c43827) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 59 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x13e6754e8)) (leaf 0x1622a452889)) (.fork (leaf 0x1961ac2684b) (leaf 0x54028))) (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61ac3182b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x16fed829e)) (leaf 0x1e230458831)) (.fork (leaf 0xf21642b819) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19222442809) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa32462885)) (.fork (leaf 0x108175) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1546a128e)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe214424811) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea35469895)) (.fork (leaf 0x14624c42883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1c43782f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18bf102ae)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d639c71863)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e3346584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 40 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 37 [38, 53, 101] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 46 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14968b288)) (leaf 0x1762b4558a3)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234464851)) (.fork (leaf 0x1021fc3e871) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1da1c43684d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e25c49887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x17def42a6)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x15626c4788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b2324638c5)) (.fork (leaf 0x108177) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1141fb)) (.fork (leaf 0x1c629c528a3) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14b8e6)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215429815) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c64899)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023045c8b1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b468871)) (.fork (leaf 0x11519b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346584d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x109147) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x143856)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xba1442680d) (leaf 0x70060))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c888))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x115195) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x1762d459893)) (.fork (leaf 0xbe1742d853) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x113189) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x157ea854e)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1a615c2a853) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c69897)) (.fork (leaf 0x14a23444885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1021c43786d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2b5)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 47 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(start h 2 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14fe9828c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xa213c26849) (leaf 0x11221404805))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f438841) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d83f)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x13225c4a819) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x184f022aa)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742a81d) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x19a24446885) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x168eca29a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xee1642b853) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x15226444887) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1e43a835) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1722dc5a899)) (.fork (leaf 0xce18c23827) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 45 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a66d280)) (leaf 0x15229c52829)) (.fork (leaf 0x19613c2684b) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1fa1f43683d) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54899)) (.fork (leaf 0xf61b435863) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x16a2744a893) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1e2304588a9)) (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15226444885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21d432835) (leaf 0xced96242))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x14785e)) (leaf 0x1131ab)) (.fork (leaf 0xe214426849) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b2354698c5)) (.fork (leaf 0x12621c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1c437867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1121ed)) (.fork (leaf 0x1b22644a889) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1887092ac)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10315d) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15a27446885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d6534a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 37 [38, 39, 101] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x145e84286)) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0x19a1742680d) (leaf 0x7c078))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e2384688cd)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21b43282d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1528f4)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15623c4688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae32463887)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18220420831) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x14a864)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1a616c2b853) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee35c69897)) (.fork (leaf 0x3105209411822042804) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21bc28831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b62744d81b) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x2bb)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1c619c31823) (leaf 0x119882))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1da344668cb)) (.fork (leaf 0x10317b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 42 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x142854)) (leaf 0x15229444829)) (.fork (leaf 0x19616c2580b) (leaf 0x60040))) (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfa1c43686b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1508f0)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1aa33462885)) (.fork (leaf 0xfe1e43b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1488e0)) (leaf 0x1da2c45688d)) (.fork (leaf 0x102151) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c698c7)) (.fork (leaf 0x12621c41803) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1de1c43782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x158880)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x10f18d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨(up h 37 [45, 5, 101] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(bitC h 39 0 0 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [67, 73, 1] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1458da)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xbe1442780f) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1021fc3c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1816fb2a8)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a23445885) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d2364648c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14c868)) (leaf 0x1e2304588af)) (.fork (leaf 0xea15429845) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a859)) (.fork (leaf 0x18e23c44887) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x202304588a1)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23a458871)) (.fork (leaf 0x1422744d81d) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3446688d)) (.fork (leaf 0x1fa2043e85d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2a453887) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 59 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13be704de)) (leaf 0x1d22a453829)) (.fork (leaf 0xd61342580b) (leaf 0x4e01c))) (.fork (.fork (leaf 0x10b127) (leaf 0x1de3446788f)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1822e454899)) (.fork (leaf 0xde1ac3182b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14f8ee)) (leaf 0x1e230458891)) (.fork (leaf 0xb215c24819) (leaf 0xa213424845))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6989b)) (.fork (leaf 0x15222442809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32462845)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1be2844f88f) (leaf 0x124641274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x153ea053e)) (leaf 0x1da2b45588d)) (.fork (leaf 0x1a21c42884d) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1aa34c62895)) (.fork (leaf 0x11621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe1c43784f) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b22e44c819) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1578fe)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be1fc2f857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ca38c51863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 39 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 37 [38, 53, 5] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(bitC h 18 0 5 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(prev h 46 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x148e8a288)) (leaf 0x1762bc568ab)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234464851)) (.fork (leaf 0x1021fc3e879) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe21b42682d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x16e2644b817) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1538f6)) (leaf 0x1722d459895)) (.fork (leaf 0xf616c2984b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x116a2b)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x19231c43847)) (.fork (leaf 0x106a0b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x110a1f)) (.fork (leaf 0x1c230450821) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14b866)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xea1642a853) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646b859)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822e4588a1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc958b240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12689c))) (.fork (.fork (leaf 0x105147) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x142e7e284)) (leaf 0x1d22c454829)) (.fork (leaf 0xa21342280d) (leaf 0x6604c))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c2344668c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x11c808))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x151872)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21e42c819) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1c237c6b85f)) (.fork (leaf 0x110189) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181c5)) (.fork (leaf 0x1ee1e43b867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844e899) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x157ea8290)) (leaf 0x15a2944682d)) (.fork (leaf 0x10c151) (leaf 0x420740c815))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x12a23444885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x118a2f)) (.fork (leaf 0x108a0f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b3)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1c619c32863) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x11e22c4380f) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1b633c6584b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 41 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(bitC h 39 0 5 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1468dc)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2780f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021f43c841) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1c43786b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644b895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xba1542681d) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a24446885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d236464889)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62ac51883) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x14d8ea)) (leaf 0x1822c456891)) (.fork (leaf 0xbe1642b853) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23644c859)) (.fork (leaf 0x19222443885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfa1e43a855) (leaf 0xccd92242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xee19c31827) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d42e83d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e29c43827) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13b66f280)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xb61342580b) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xf61bc35863) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x1e22c454891)) (.fork (leaf 0xee15c29817) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f636c698cb)) (.fork (leaf 0x13222442809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0x122814))) (.fork (.fork (leaf 0x10ca17) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x15369f28e)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x1a214426849) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235469895)) (.fork (leaf 0x12622c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x14226444819) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x188f0a612)) (leaf 0x1ea2d452835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x101133) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2344280d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de544a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 46 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 61 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x144858)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1c43682d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x17aeee2a4)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x15229444885))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13623c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ce32463887)) (.fork (leaf 0x101177) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10ea1b)) (.fork (leaf 0x1c230450899) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x15e6b5294)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1a616c29813) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3105209411021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822fc50841)) (.fork (leaf 0x1e21c436831) (leaf 0x120810))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2bf)) (leaf 0x17e2dc53837)) (.fork (leaf 0xea1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a625c4a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346584d)) (.fork (leaf 0x10a17b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15229c51827) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x141e7c284)) (leaf 0x1d22c454889)) (.fork (leaf 0x9a12c2280d) (leaf 0xc3))) (.fork (.fork (leaf 0x1520a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b43582d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x173ee02a0)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21e42c849) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444809) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19a31442845)) (.fork (leaf 0xf21dc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c23045089f) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1576a7290)) (leaf 0x1da2c45682d)) (.fork (leaf 0x106151) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c69897)) (.fork (leaf 0x18a23442883) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18ff182b0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x10915f) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da394718a5)) (.fork (leaf 0x11518d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2a452885) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(bitC h 39 0 2 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 63 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14ce9228a)) (leaf 0x1d62b45582b)) (.fork (leaf 0xde13c2580f) (leaf 0x3205404805))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f871) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1da1f43682d) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x181efc5f6)) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1021e43a859) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c629c51883) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x165ec4298)) (leaf 0x1622b454891)) (.fork (leaf 0xea15429815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c236464899)) (.fork (leaf 0x18e23c43883) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x20230458841)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xde19c31827) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1d43685d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ce2a453827) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 44 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 59 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x13ee764ea)) (leaf 0x1d22c4548a5)) (.fork (leaf 0x1961342580b) (leaf 0x5b036))) (.fork (.fork (leaf 0x1520a413825) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd618c2582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1706d929e)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xf21642a849) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15226448889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca32462885)) (.fork (leaf 0xfe1e43b867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x124e42482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1546a1540)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1a21c428849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12621441803) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1de1fc3886f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x18c7112ae)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 40 6 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨(up h 37 [38, 5, 101] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 46 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 62 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x149e8c288)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xa213c2580f) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1e238468891)) (.fork (leaf 0x1021fc3e841) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1da1c43682d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49817) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x17e6f52a6)) (leaf 0x1722d459835)) (.fork (leaf 0xf616c2981b) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a177) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1161fb)) (.fork (leaf 0x1c62ac528a3) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x161ebc296)) (leaf 0x1822c4578a9)) (.fork (leaf 0xba15429845) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822e450841)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23b458871)) (.fork (leaf 0x1422744d895) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a32c4684d)) (.fork (leaf 0x1fa2043e875) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa212423845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1438d6)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0xda17426845) (leaf 0x73))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1a233464891)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1c436865) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13225c49887) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1776e72a2)) (leaf 0x1762d459833)) (.fork (leaf 0xba16c2984b) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6785f)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32463847)) (.fork (leaf 0x1ee1e43b837) (leaf 0x123896))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c22844e891) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x15aeae55a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a616c2a853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18a25444885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xe21bc36851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc76871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x2b7)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c619431823) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1151cb)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [34, 46, 54] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 48 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(start h 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15069928c)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xe21442784d) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1021e438841) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21bc3582f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1b22844c895) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1722d44a835)) (.fork (leaf 0xfa1742681d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023f47a87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1696cb29a)) (leaf 0x1822c456831)) (.fork (leaf 0xb215c29817) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1151d9)) (.fork (leaf 0x1922a444887) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d2394648a9)) (.fork (leaf 0x16a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc708c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c6a7426184c209c610a8d3a84c30984138c20f04e30974138cd2504e3349c138cd1b04e33474138cd0d04e333e4138ccf304e330f467a4019803209c6133827184d609c600d827184d209c613182719bce09c608e82719b8e09c66f282719b9e09c66a782719ac209c66b882719b0209c66cb82719b6209c66c882719b2609c66c382719afe09c66b782719abe09c66a682719a8a09c60aa8c0a823b006c08ec261023b085408ec267023b09ac08ec263023b09a408ec025023b0474138c25f04e33654138cd2504e336bc138cd3b04e33724138cd4f04e336ac138cd6104e33644138cd711b01006e00d827184d2360a00dc01b04e3098c6b9401b84d6006e00d8d6284d7099c135c26b1aa5099e1338271842a34f2133c26104cf099c6954261841e09861308d0e841f341c107c20f1a11097e12f8db680330064138c26904e3098c138c01b04e309ac138c21504e3099c138cdcb04e33734138cdb704e30094138cdaf04e30474138cd9504e3360c138cd7304e3358c138cd5304e334f4138cd2904bf346c12fcc471a3904766db811d9b0e047662e8d88804b36dc012cd9d004b31846cf4019804a0066135801980360066134801984c6006610a801984c200666d980199b6a00666ce80199b3e006608e80199a7a00666a980199ac600666b980199b0600666ca80199b2e00666c380199b0200666b880199ac200666a780199a76006600c825f9a1e097e692825f81fe346a00ccd0700330064684411d84ce0476130811d9a520476695811d9a3a0476687811d823a3422012c25f004b09a4012c263004b006c012c26b004b0854012c267004b0984012c25d004b3664012cd9b004b361c012cd83004b35cc012cd63004b3544012cd53004b3514012cd3d004b34a4012cd2b004b346c012cd11004b0094138ccf319f109ae10a826b84d634fa10acd33042b085469a425f84d2097e12f8d8484d335dc134c0031af1097e131825f84be35d2131cd6704c708ac6b4425f8036097e12f8d6480370a0c00dc26b0037355400dcd570037351400dcd3f003734cc00dc01b1a69097e12f82638506356212fc26304bf097c6a1426384d2098e1318d3084d309c4134c2691a3109c6142827184e23412142d0e7050b4394678428384be0a0e1358d4084bf098c12fc25f1a5d098e134826384c6345a134c27104d309a46814271a1ca09c68718cee84d7097c135c2671a59097e131825f84be3452131c26904c7098c6804269a1c609a68708cec84cf097c133c2611a25097e131825f84be33fa131d0e104c7437c675426184be098612e8cfc84bf437c12fd0dd19d1097686e825da1b6339a12dd09f04b7307c84d400b80163e1212ac00b1f05094e0058f80849f002c7bf424b80163df2122cf7b001730547bc40098012002e64e800a84870024121cc9b0015001e00480079932002a002c005000f325c0034241800a090664a8006847b001411ecc93000d08ee004823b98de002a001c0050007316400340018002000e62a800284630004118cc53000508be000822f98a2000a115c0010457313c0014215800208566248002841f0004107cc43000508266108209982e30c2101cc1f040730546174201982e08066108c2c83ff30540ffcc1f185507f658a800a83f72c4400541e39612002a0e5cb07001506fe577800a837b2bb400541bb95d6002a0dccae9001506de573800a836b2b8c00541b395be002a0d8cad3001506be00581af959e00220d6c00b035b2b1c00441ab950e001a0d4ca83000d069e54080068347298c003419b94c2001a0caca5d000d064e52d800683232964003418f94ae001a0c6ca55000d062e5298006831329440034179949a001a0bbca47000d05d60038175947e00120b9c00702e728f400241719422000a0b7ca0f000505b6506800282d71ef400541678f6e002a0b0c7b10015057e3c5800282b71e2400141578df2001a0a9c6f3000d052e378800682931bb400341478dd6001a0a2c6e7000d04d63558002826719dc00141278ce6000a08ec66f0005046e28680088233142c00441138a120022087c50700110436282800882171404004410989fa0022078c4fb001103be27b800881c713d400440e189e6002206fc4ef00110376276800881ab13ac00440d389d20022063c4e70011030e00480c389ca002a05dc0090177138400540b9801202e626e800a816f12bc00240b5895a0012059c4a9000902c62518004815f128400240ab893e0012054c49d0009029e2438004814b121400240a389060012050c47f0009027e23e8004813b11ec002409b88e6001204cc4710009025e2378004812311ac002408f88d2001203fc00500ff118c003407d800a01f6230800680f7001403dc45f000d01e6002807988ba001a03bc439000101d621b800080e710d40004071885e0002037c28b000101b6144800080d70a1c0004061850a000202ac1bd001101360dd8008809706e40044049836a0022023c1b3001101160d78008808706b400440418356002201fc195000100f60c880008077062400040398172001201bc0b3000900c60578004805f02a40004029814e0002013c001004f0274001402380f20002010c0770001007e0398000803b01c4000401b80de000200cc0470001005e0218000802b00fc000401180720002007c0370001) (ReplayFast.packedGroup 6 0x2f120c4cc1d03132af40c4c189157113760f684dd83e2309a26dc93b12f9135e38284d7913a233226acc0b09ab05f426acc5b02fd134e60484d38cda134e6548664895b12b4269cb83181d134660584d1811a05f2184cc0f06130b041844425884a306a266c9050525131e24981fe898715e4261c3bf09e113060458c0a89732e3c25cc5db184912ce2bd85b8895f2c6c5e64427884e306a256c59f184506160c28c0a8957303c255c2c1060f0c1c60744a9928612a660784a985820c1a253c5bb1845129644984a591320cba251c87d09472234250c1cf04e9127e25f849f983a127e55c849f9446306a24eca6f093b299c100410d84ea043613f810d808e0436086820282f705ec60544998a5609d2245cc1b09172c7c245c1fd1409122610d848983a20102243c0cd090f02fc0ff41af8f9206be44d88d6835b06bc0d6c1ad090f153c243c47f184912166128485971a121649d848597f22fba1fbc3f718310ce619c848586ca0ec2241cb4909072d1c10444818afa12062bf88ca860b0c14607447f96a611fe5ab820887ab1f8c1ea447d944e11f6515856a88f7304c23dcc0708f721f44bc4477983a11de55c847799b22b0223ac0cf08eb034446a4473888615aa238cc0f08e30e04181446f887215ca236c1c508db076421c4393981e0e4e1c988f286a70d4c236c2a108db149c13a446b89323062181c303181d118e231902088c31184837446988c6408a233c46320491196230907088c74074231c241203d11868358461848641b220ac4152069117e20a903688bb105481c4459a11211662a7908a889b24d4226c93b089b24f4226cc0f089b3094226c5930605089614f822591060892223cc13088f1904223c2a1075910ee00384f08873150c21cc53b040510de49d897e86170c2c607443594362ae21fdc3fb183110ce2488433891607fa218c94312fd10be11a842f8a3a09da20ad031082b001481944138f4e104e485897886db0db41d8433f855a0cfe19f82da88232ce45e2440f83a6103e16c88ca88132a6c100440397da30921ffc89311a50ff606783fd8e1a0fd60bd83f3811630221f8c89311a5010610d8041843a010602083ef81de080a1f6c05f07ed017602e83ed8d1630221f4c06704350f9659d83e58a5a306a0c7cc25031f303c0c7c18f07cb06241f2c8ed07cb06ec5f443e3821a0f8e08c857287c32d241f0cb5707bf15cc1efcc910ad906560ca83dd828a08021edcc0f07b723cc1edc8ed07b7225c1edc19504010f66547820087af303c1ebc89507af1fe447942d7819e0b5e0e982d785ae232a1c9c39307ab1fbc10443d197162fb21e7c35f079f0df415243cd8cd630221e4ca2b18390f1e50d8c1a878b126c1decabb183907860f08274875f09f41cfc22d073f08d4101439d8126306a1cdc62518490e663118c248727303c1c9c7e307272254479438f8fa20e3638688ca871707cc184438998260e260d08978870b25e4609438387fe30621b9d0d721d100060008ffc86e300047fd436180023fe21adc0011fed047608e8eba86b3047475c434f823a3ada1a5c11d1d690d1e08e8eb28687047475840198032392207ec0fd1c690cf607e8e32866f03f4718433581fa38ba18dc0fd1c5909c61388e0e862709c4706430f84e2382a186c2711c110bf61388e068037006c6fd426b84d6377a133c2671b510bde1338da6850f0a1c6c642f3850e362a134c2691af90bae1348d7a84c7098c6b642e184c635aa130c2611ab905360a68d4a85bf05346a44215842a34e2169c2151a6d083e1078d0c859b083c685425d84ba33ea165c25d19f10b2686d8ce4858f30845d142c5982e2772161cc1f0b490aee60a83e4856b30541e742b395723072157cc09055f00ac157cc3300590a964bf8c12806b00d460442a38b26303a14bc893052f227c14ac309181d0a4e3e588ca852303cc148c0cb05231234092428d876e0fda145cb8d17910a26076828980a604aa141c00f184d08c62a082318a92080a000cff3000300047fa411d9d5a04761188eae803709ac00dcde30037006c08e426b84ce09ae1358282803709ac00dc01b1b61099e143826784ce363a135c26704d709ac6c942879b0e0a1e6c480cf819e302a141cdad0507370c141cdc5050700946d3426784ce0a0e1348d7e84cf099c141c2631add099e130826784ce357a130c14d04c309846a6414d9a8a05366a38095812a302a00cc0fd0033006471b40fd9c5203f611d8e2a8033006407ec01b01fb09ac07ece2501fb384c07ec28501fb053407ecdc701fb36bc07ecdb101fb367407ecd9101fb03f46c3414d84e2053600c814d84c20536133814d84c60536135814d84d20536712814d850a0536713814d9c1e05366f5814d9bf605366f0814d850605366a6814d9abe05360a682879ade0a1e6bf8d92850b3854142ce13050b31946db414d84c20536133814d84c60536134814d9c2605366f0814d9bc605366e7814d9b8605366d6814d850605366a6814d9abe05366b7814d9afe05366c7814d9b0e05360a68c0a8507373c141ce1305073514141c14f18150066138801980323842138ce0304e308bc7024019803209c66ff8dea823b04746e3401b84d6006e00d8d9684d709ac138c2691b0109ae135827184c635c2135c26704d709ac6b0401984c20062133c26104cf)) (q (ReplayFast.packedGroup 6 0xb4a164c2cd05930b2467b460b87e63062277c4ef075915de2bb8c22888f0b8c305418f980a111a0c6c18d031d0d4e3e583528c372cb430d44c3800e130a363c4db182512a627084a889e3001c27844138826304a2dcc5b9184506960d28c0a842b08546054407971e101a258c005096102f600180bc8d8b25f460946c392f6304a215c42b18350fe61fc8c188d8316e461146bf97d23092016c02d18111af64768c0e8d7723d460746b991e6303a35bc8ef181d1ad65608c1c8d632af460e46af95863072356cabf18390b0e2ca82c2845f280c60d4197845e065a30ec61d18491aae4e38c188457001c56e40ad845602b21d4c3a918250eb61d68c128b7b16f461145c18b82308a1d3c3a718250eae1d58c128cdb19b460446698cd230220bfc17f181506060c08c0a8307060c60544298852306a23cc23d08f110b62168c1a82fb05f460546a995723072015c02b18111a9e4e28c188d4b26fc60c46a3937a3062350cc1d0d432f24350cbd7158503464fe8c1a80b7034402dc05b023d1a7e5138b768d3b2bfc34ecaf904111a6e072869b81e607fa34cc23d149d16965a585a5969a30a22cac5950b491a5e44984aa841f083c69045c98b923b0234ac5c91d851a4e2e48ec48d233c6478e468f9e323c7a345cf191e351a1e7a08f448d033d047a3467f9e823d0a1b3c3671ea919f61b38f568cf30d9c7a945c78b8e405a33bd03b2079170e2e190668ceb41cc83a45bb8b7641f2339c5c91d8d19c62e48ec88cdf3c64790466b9e323c8a333cf191e4919967a08f488cc73d047a546619e823d3232fc3671eb119761b38f5a8cb7171c80c46598b8e406a32bd03b207d195681d90408ca7170c8344651a0e641da324c5bb20fd19162e48eca8c830d9c7ae45ad8b5a42fa00dc01b1c8d16a62d490a68adf15bc85740198032398231ac87d0c6b21fc2b5462f83e6088a1cecb31073918a60dd8629919618a638c82008c4f070c313c1d7040518960538625813e04922cac5951845188e11986238102142a310c0950c43024c310c08b0c43306c310cc090c4326244fe461f965e187e595861f873a09da30dcb2f0c372cac30dc39d04e9185e32486178c8a30a230ac0670c2b01a44de460d8126183629a82748c1703cc305c2ef0bf713ac19745f7981617de25b85f7827e06022fac0591811173660e85cd97ee17320f0c7d103c31f2c0f0cc0903c3022c0f045eb8fa230222dfc5bf1845179e3ef85e78f9208221f9ca7918390d4e3ea83538fa20d4e1f983528bc7032408f45df8b72308a0ddc8d30377052446541678376059e0b382088bb7035c0ff45d1843617460eb80408b9b2a3c55e4507912a2352256cc250b95101e25684078c162fc2200cc25080312b4283436f91262352165c66718110a161b7828592aa303a138c5b91845097e5fb8bc884bb100412ec407184d08560578215816e060a0d2c0a9034b02cc0c1414d834a302a0a1c14303fd03f61ea88f2804b00946df40198032006e07e801b84ba006e133801b850e006e134801b84c6006e130801b829a006e10a801b841e006e690801b9a36006e00d825f9c42097e709825f85ee097e0818d9c84bb097412fc26b04bf006c12fce2104bf0a146df425d80360976711825d862609766f58df6804b0974012c02504bf0bdc6e0425d84be0976107825d9a42097610a825d829a0976130825d84c60976134825d850e09760128da2841f083c12ec25d04e30b24138cce304e33384138c2cb04e333cc138cc3519e9006e138801b803637aa2e4cebd0b930a7c75f43678b920d9e60983679ea20d9e1b38f4e8b933d442e4c4e11e9d171e80985c7847a40522e1d0630b87001c83245bba0f216ee004907a8b5b42ec2d6c4b9217116a685085a996fa428a2b7d0a90adf42ac2b7c56f0b4b12b4612456f8ade308a2d0c4390ad907de21c839a83df07dc0f7c1ef184d00ce7c3803393163e22009cf9b00273e74009c9ab0027267c614400d80660036009800d801a309a2cfc0590435166e074859b81da309a2c6c4e90439162e4788c0e8b131a24604457f800a08022bbc5c10aef164c29b419b833608022bac8990aeb0b04607456fa15215be2ca90aa8acf07242b3c1df0871158686590ce8abb164c2e0455b9846156e2cc85bc8a83032c2a0455983d215660f28c2683f307ac0fcc1f90405155e14e8557839a09f22a7ce4b0a9f1fc472644f789ee09f22a0c067023d14e63318c088a6f309429bc4ad0a3114b61fc852d98760e0a294c2150299036660580d98116036228ccbef1849144634186628a1f3e1c287c9971f1114164c48c088a07141428140db9816036e0bd80db82fe036e06d84ea8a1b1c84286c7290401142e13b850b98fa09fa284c0950a13024c28140d981b205ea283cbf11849141660d8505995a2812281ca01183514065f58c2489c30df427044ff8b0e13fe2be8bca89fb307427ecc0709f7289c55c44f9983613e621484f9988210b227bcc3f04f113d64a184f5855a303a279c08b09e7072413a44ef92fe13be4c184ef834a0ec2276cc1d09db285c276ca9d157913ae09b84eb827e07fa274c1f309d3079c10144e78b2616ea272c2ad09cb0b0446a44e3983a138e5498abc87031e9c60e437586ea0e061c084e3982613864a28c0e81830394060c0c10251137e60184df965a) (ReplayFast.packedGroup 6 0x11e2296c52d18311c4660e871187b21ab2385cc1d0e170f64356470989561c26254870986ea3092383cc190e0f110c1fb458d987216360ec858c8e0700c4381c0a703fd0e861d083848e03346c380c0691a391bf676686fd8aea3b3a37dd08b0df708c484446f19f961bc67e486f18de21bee4e68c2883eb39340fac1f51c951be60e686f983a61be60e786f991961be63868c088def08b437bc2bd06651bd660486f5812a1bd604986f58a721bd64cb8c1a87b32a5c1ec423b847611fa379c0e1040505066e881418282373a378cfcb0de327647e446ef89d20c0a376cc090ddb0b2c376ccad0cd91bae84586eb88fe4222373c0950dcf024c373c08b0dcd1ba60e682748dcf14e4373c98918351b9659c8bce8dc7073416d46e1a1161b865a790888dab0a7436ac27d0dab1b5411143bf877e10ea2acc4830a0107be2ac81ef83de080a36fc29907611b7638f82008db33f2c36cc9d31f911b2e7d686cb9f521b2e36586d88db71b4c60746d99f821b667de86d99fae1b667e986d98cf21b3633b86cda00e1b3680286cd8d9a1b6634386d9a0ae117a256c94309591b5e3598c288dab011c36ac2030dab03bc2b946d389d2088a368c05f18111b3e033821a82673064099c67b02671a9c099c13305951a2e611868b8c4a19ce24685bc8ca3304c328c63d074d191608980408c83125c61145e588fa113e2278c188b93306c2e4ca2501a116ae1f185ab8a2e09f22d4cfb71fa1169e7db8fcc861b3e347cf4245848a3e9217ecf8d1f49093e17e824e84c70c34131456f85fa098a133c2670ca114a6775865085e7099c17944d99dd60bca166c2cd1da511a67348e82866b39a4744431b9c7e3942143ce3f1cad0986130828684d309a4143424b8b920916122824b84960c3618d82d38b56099e2d482678b4e099e16982678ade099e294826789b2099e2348267866a0986133830c841f083c13042f7841e0bda012c20f00491786107868a8b93083c3394245841e0912125c20f04950c6e107831a8b57083c32245a9841e19022d3c20f0b910b4e10782d28adf083c2d44529841e15ba26cc20f0a5111a61078468866b083c19a430d841e0c32232c20f08c9099e107826688b72aac4ef4387870e116a07dc4d901f50fae2d583ea87a717941e943e78bc2169a135c5e107cd081e2f08206804b0094135468b804a376217bc2f70d1511962328dd484c309846ea468b84c2376a133c26104cd16b62d690c484b7423c12d467fa11e19fa22fc45f210d105620a868a8d9b105482640019fba000233ecfdd0cf91b2e7ed867c8d2b3ec47e246939f5e3f12338cfb11f8d002e0058f968cbb19c47cb434f8cba0d3a332c65d0cc9196e32d86648d233b8c77d468f9dc63bf208ece930239006600c8e7a8627006473c426b84d60c4a232c4651b7509861308dba8d03432486742c999e60b22230ccf308c1117622e908486cf0d9c340468b86ce413a343c36720910d661ac90468d030d64825426184c2368a012c2610049119613084648b5b42d42d6425ba132096a33fd09704b5117e82d845e882b402c20a40019fe2000233ecfef00010dc67f683708cf33fac1b843619fd20d8233bcfe706c10d6e7f2835a8ceb3f8c1ad46738ce63e82122c2451f1d19ce1228f8a80173ddc00546719eea002a12acf7304a919be7b8825484a73dbc129466b9eda094a127cf6b049d199e7b4824e8497199c12542639eca092a122c2630489199e1318f66869f3cfc1a746659e7a0d3a1a5cf3b0695198e79c834a868f3cdc1a346619e6a0d1a1a1cf330685197e79883428637197c18d42fd9e5a0c6a131c26305f9197e1318f2e8cbb3c5c333465b9e2a199a32ccf130cd5195e788866a8cab3c3c33746539e1a19ba328cf0b0d1d1926784868e8c8b191434842f39e0a1a42131c26305e51916783826384c63ba2320ceed04c7098c76845c984c63b5208eceab02390bae75382ea8b8f3a9417542e19d460b822e1cea105c10b7e74f82de8b773a7416f42d38b760b4a166ce9905a5098e13182cc8b773a6c131c2631d0116a6742826384c6399a2b7ce6b04c7098c72745299ca6098e1318e3c88d3098c720433d9c3e0cf219bce1d066d0cd62348334850f386419a426384c60a1a234c2631c350c4e6fb8312861f37d418744679be60c3a186c467061909a66f7830c84c7098c13444679be2098e1318dd284cf098c6eb402584ce009217bc2f70049098e6dc826384c63682232c2631b49083e107852886e7434c1b94463a1aa0dca164cce10591118667182c884b715bc12dc25b0b51117e22f864888bb11742dd445f88be194222ec45d0ce9117e22f846488bb1174230445fa0c2194a22ed05f0b85105620a865486cf0d9c32b435986b219da20ac46308b90d9e1b3845e86b30d6420a446388c640ba1b3c36720590d661ac902a88c7171c233436786ce11a21acc35908c5171e808865886cf403c32d4359a01a171a122cf6304890d3e33086408697198c32e43478cca197a1a1c6810cf90c6e343836685fb19e417ecf2b0cfd0bce781868a823b047432242eb86b219c2170c34f0ce50b7e1a5869285a70d1c34a42cd8b920b3674b8342850f385c18d42699bda0bf2130c261050d098e13182f284c309841344263859a0baa130c26104c50b3617082cd9ab60b3616f82cd9a3e))) (q (q (ReplayFast.packedGroup 6 0x304c3dcc9050d8d1ad660e86b594361ad23dbc05f04351ed604687b5897e05ea3d9c03f00a50fbe08c83ee8f631dcc60447af8a8615ca3d6cfcb0f5b275c7e441a7834e08ba157c02d055f0abc3d6c01f184d1a660e0869983a2080a2d3c9850d310d6e33a835b86b6169e3be85a68087010c1014313972a2f2200cc01b00330c4c00cce65003300643d6ce4b0f5b31d472640258e0200960128dea8efb3f7c3bec77d1fc11eae81387ab8f561eb660c87ad8c8240a23d5d0270f570fcc81447a5a1061e961f290808037006c3b8ce390ee3074c71d40199cba00621dcc3b90ee31dc460c47a3839614023d0c495094d0086076802181d2008634d802181360082325c2b10c951e6e2208c1a80c30a8403043c19f0e0f061e08f888c9703941834461926a260a0fbc1f718490b2623082c98c960b22202cc1b080b07fc202c441080b1014214436998120da61db802a828f19a40a3c1470a7101861b480608e5f3074397c7a70d510da61a6879e80c30da4030c72f00c301843cdc34d0f372cf43cdcb390f37306c3cdc52f0f370e9c2f2cc1d0bcb1e9c3c7452f983a14be53b852f88e630621b4c72f06d30d341b4c369076100460088c2686d314bc1b4c72f06d301841b4c34d06d330741b4c3690bcb30942f2cc230bcb1d842f2c7a70bcb1e3c2f2ca7b0bcb15cc2f2c611094d0da6397836980c20da61a6836998460da63b083698a5e0da660e83698f4e0da63c783698a5e0da61b485e586be179660785e5983a17963d385e5850a179653d85e594e217962b585e5894e17962f2879b8b2a1e6e358879b8b9a1e6e1ec879b8a1a1e6e44b858a8f1f1e3c2b5436b94f61b021b4c34d06d3242c1b4c90106d3303c1b4c1cd06d30da41b5c36b0f3709d43cdc2230f3715ac3cdc5730f37021c3cdc0810f3707c43cd472f8c7e308a24dcc250937054c39e4311836e0822030c0cb00c30d34030cc2300c318fc030c06106232ce4188cc1b06230c4424dc585093516be0498280893703ec24dc4eb0eb503ee61180fb8c4a03ee24684a681f3303c07ccc2301f3111407ccc1901f3126c07cc49d01f3049407cc11f01f3129c07cc00301f31cbc07cc05101f3189407cc0e101f30b0c07cc0f901f703ec2d7431198460c462ef83118d160c4624983118eb613aa030c34d00c3308c030c63f00c30ec4030c0cb00c30734030c61b00c314bc030c55700c309d4030c3e300c315ac030c57300c3021c030c08100c301cc030c06106230d8c188c3110f43309c3d0c2db0f4301443d0c5830f4307bc113479f839a186a3cec72d0d711e6e0398c268f33189c3ccc0e105290a161ba82848f2b1a243514793896e1e4e25e869a8f23166414a478f983a1e3e2f286a884e31254138476b8ed6302a3c6c51d0f1708d413c478983521e265ea878997b60f6a3b2cc1d0ecb1ac43b2ccd50d590fde02983f68e4715ac391c56d0e47148c391c5170de50e4e3b28392857b0af439147878cfe1e168458785847642223c1d0010f070f247ff423b847608c23c0cf9d0f0332347cd43cb9f0e0f2e1e58f888eff1f0c46a44cb8b2a16f2264ced71ddd03d682180f5a08a03d626580f5899207fa056cd9d015b03d46cf406580ca02b23becfcb0efb323c7e4477b87b21ac2042c233010b021413c477985163092327c4610c9f193c164477782f21db23bacc130eeb0a643bac63f074d1dce60d87738d9210aa3b8cf870ee326447c443fb95f60fee4c7822a814b3064052c067014b0484052c0a507f30fe41fdcc8b07f51dbe60e876f893a1dbe34c876c8ed311043b4476d983a1db61ec876d893a1aba222c067088906de28081b7836e100a3b5cc130ed7067c3b5c76118451da627581868ecf1674183476591f6303a3b1c4410ec713ac0bf46478c8e190e3218c288ec3304c3b0c63f0ec30a841d3475f8cbe1d7e802875f8cce1d7e33b875f9f221d7e7ea875f9f463ee23aec4eb0eb706143adcc4d03011d66275832a8eaf02043abc13b03090176344805d80ba1d5e60c8445892a047a220c4b5088312ec0ff438397121ca2056c4450159014e032805280ef306403bc44100ef15c403bc54500ef01dc1c1c0df070510367e5840d881a3f223aac69b02491d4e6ce87538e5e367a3a8c09909d5168e60785a38d36168e18385a38b4607fa3a7cb8d179510ae60d842b9436109203ac57100eb01d421546cd85fa1b367df86cd9fb21b3633c86cd861a1b367dd86cd9faa1b323a5c7d9181107560ea859e8e93263434c474780ce1d1e219811e8e8711243a1c0630159020e04187438112309a3a0d0430e832a8c822473d87b2100a142c285184915fe39b857f8afe07fa396c7fd0e591ce61e386208e271b3c60c449189221c4a395cc1b0e571cac39cc0710e73322c21347338c9a134a396c7f9041110964c480d080e3306c038c42900e31094038c3b30e5500862138021884a0086010807180e2309a395c0ed0e5703a4395c25d0d351ca661283648bd703242f5c5eb119515162a287298a7a080a392c1250e4b3114094405380a6309a1fac70507e91c8e116833082a71af40a9c1530d710ee67c383b987723e2211bce7f046f08dc73e471f912a1c7e3e188d28e3b052438ec1450b151c6e605871b89d606021fec3fd18151c5e27a871786fa0a5238ac1d10e2b13a410e47138766) (ReplayFast.packedGroup 6 0x1d7e351875f9f261d7e743875f9f4e1d7e2dd875f9f7a1d7e76b875f9fb21d7e777875f8cf21d7e324875f8ebe0532405cb7d0b7d20264048c1284572cc4115c9870455102654984089013220c404c905070900ce1b180338066306a403c1cd07d11fb63f68c0a90071c0440140c7821a031e06382748c6b289c31acc4b0c6b186c31042ab8ad60aae31a82aa900b2df4402c5ed100b12e45e642ab8556304a401c56b10072df4401c5f91789200660988018f4e1ffe60987ff926a1b123fdcc250ff70dd41cc47f998261fe648087f992861b123fbc41118351fd660587f586821d72377cc250ddf0e64377cc9f0c39028608f80a1814204a21f7cc0f07df0ab41f746bb89261aee2c2847887bb1bbc60741a383460f761ee86ba8fe70a7c3f9c6350fe7327c2b8474b819e1d2e064874b8e96232a3d0c7a118151fc67d987f18f020c323c1cfd50f070dc43c1c3610f051fb61a0871a8fd71534613478388b21e0e3c187eba00a05320a1cb39179104e609c81428227043c089c1130961174629d85d08fd30dc43f4c14d0fd340141b0c67706c30d843f4c77d1f9d036660580d986ae03623f0c50d0d751e860c187a198ce05ea3cccc7910bd036e60580db8682036a1c6c7d90719125e6118497892e1b0201bc03703fd06d63d08c22836306d40d8c1b104111ae661186b9892a177a351ce6f0d4707d418d41a38d72068e0d186ba824f1a8c093c1270d5510ce34d8433886604823bacc0b0eeb05ec3bac1850eeb12f4275461180d2048204fc6c1013f027c2e0445f96fa170222ec45d2119039e6ce80e781ce367a20ac3370f890fbe34d83068797160c2e043b98612234a0a6d007029b10540a6c687029903e659680f9967a03e607c83b98f8e308a1d4c1c30753075c1d4c11907530fbc3cc40f981f20ea631f8c2281f3307407cc0f9075330141d4cbf7075330941d4cc0b07530a9c1d4c3a906c90d8e1e5836387723022169c41505a70b4c0a6d05708bd03e661180f9967a03e659680f9854e03e62b980f98fc203e659c80f9983603e660e80f9888603e660c80f9966603e607c814d829a0d8e1b1861187e6184655686118fce184636086118b2a18463f48611850a18463088775984a1dd635f877588fe1dd611d877581ba1dd6643877584461dd63ba87eb92de0f5a3f4c0f90fd305343f4c2a70fd30ec43f4cc0b06750d8e07c8363829a0d8e153836386c61fa61d887e998160cea3eec21b0fbb0374020473d9c9a1cf63968e4a8b6730942d9cb8d0e79126e3ee849b8fb2112e2fa821a86c7126c1b1cb7d06c70d8c225cc0b08970a14225cb2d08972ce4225cc1b08973074225c0f908970534225cb3d08970a9c225c57308970d94225c33b08971dd4225c96f08971e9c225c44b0b67129c2d9c0910b6712342d9c4eb0b671d6c2d9c1110b670b5c10d444b984a112e5be844b9672112e60d844b983a112e22585b3966616ce2d987e98fd21fae5c587eb8d5e1fae54b87eb8fd61fb660485e380b2178a3f5c7d90c511fa661287e98a6e1fa611d87e98af22f2a24dcc0b09370a1424dcb390937306c24dcc1d093703e424dc14d09371f8424dcc0f09370a9c24dcb3309372c8424dc36509370cec24dc5c109371b0424dc7750937165424dc09f093725bc24dc493093713ac24dc75b0937044424dc21b0937087424dc2d709371cb424dcbb709372dec24d459f88da167a1b1c0f906c705341b1c061181503e63f080f9967203e660d80f9888603e660c80f9889603e660580f98d5203e660e80f98fce03e659e80f9965a03e615380f98ae603e660780f9833e03e653b80f980c203e61f980f98d8203e65be80f98fd203e630880f9984a03e653780f98eca03e62e680f987b203e644b80f9867603e61b180f98eea03e607c87eb91f21fae06788d08fd30ec419d47e18fc2302a3f3c3f3094d1f9619d87da8fc3308c3f0c35f0fc30a9c3f0c63f0fc3067c3f0c3b106751f1e15387c78c7e15aa27ccc0f09f31aec27ccccf0d6d10b627c842d885210b621687c7812a1f1e29c87c7932230223dfca1b0f8d1166849845988b219fa115caff04572de411543ad981e0eb644986ba87530eb41d4cc6b07510e0e5e48383978a0e0e1c187bf96f21efa3edc35f07611f5e04587d798121f5e3e886e68fab0f5435d47cf8b0e1f3e2be8bc48f9b289c60e47c78a4a306a3d5cc250f57250c60747a5926a1e9649d87a5981e1e962c98c248ee315b43b8c56b0ee3148421c470187ca15aa366c1a70d5d1b2e5138c1c88cb1e94232c7ab0d990d9e3d283678f561b2a169c7ab06cd092e3b8824b8e02092a08ec771023b1c04169401980320472107c701041d0bde38082f6867b1c0423242878ee20a1a130c70104c10096012833c8bc31c042f042458ee20916380824484cf1dc4133c70104cd10563d5841486371dc418d445f8f4a117a22ec7a508b91a1e3d5868686b31eac1ac42f38ee20bce38082f284c71c04131c77104c51f163b88e428f831dc4722401b8036397a02bc057184d1efe1ea87bf86be303a3dec6890f7b1a3410d4497892e182a21ac4351839161e2c38c228de7016410d441d86ea1076612841d9286107660783ce8833043c379400d9812003621f800d8832003620e800c8f77303c3ddc5990f7703bc14a479598321e564c487948f73)) (q (ReplayFast.packedGroup 6 0x2de4061c7df07f502e606180b98172212e340884b8b5a212e37d867e90934004424c3c91ffd211e1d388478762211e43a8847850a260a422c595094d210e50d8c1890832684104446190ea118241fcb7d107f15f45e2483d910620f647f8982907716542e043f598160fd606783f483c72f140f1c1e3179520ae3e8882b8e0a20aa41cc031130520de7d188378cee20de7df8fd28d8f304c363cbf90d8d11ae14e846b8a7615ca11fc573047f15ac11fc073047f038411fcc27047f08fc10143f387e611aa41acc05178920ce43e89828e07047c381c70302411b4661186d1892a129a1b4c6d106d120c651186a8905f14ec274482d981e20b6185882d990a0c12016c035005b30ec01644c5984a1316262861c81471c1446b4037816600de05180368f7f1efc23e43a183420e8614f83a09057227446b4827829e0caa412c29d0d9d1ece39287b38f66047a1bec37d104b0dd4412cc0f104b2554612482380b2047a346c19f0711107634681f887230e4420ec29f083b1074152439583420e561ca86c49043024c60547eb980a2f223d8c54b0fd5113e02c844f80ce113e3d88c1887930f24227481f812612623fac06702451fce53d8c1c8fdb2df4465479d8d4e1e7665986aa8dd33074374cc0109f51a36004872c89f713ec60e4647983a191e35486478f7e1e3a2edcc050709161e2ca85878f4a161e2c98587844613063ce8c0e89230a7c248c2990709046e199811b82360cba23ac33108eb02dc199442d928610b6607842d984610b62cc85bc884303c411144179f6a105e3c08fb281b7264429c403989722f22018cc0b00630d5c018cc0b0063036c018c0390063306c018c1a10063308c018c8c90063231c018c587006318fc018cc1300633074018c7a70063032c018c75b00631a2c018c423006305ec018c7f5006301ec018c493006311e4018c491006316f4018c4170063106c018c42100633064018c0310859108e25d84ea87270a7c1c9c87d0727024c374432797162f2206dc1a101b700e406dcc1b01b7161c06dcc0b01b7024c06d4171981605c6065817189261fb206dc09f011d0316078810c811f302c047c0db011f1104047c4bb011f03143fa40398072023e1ab8c0a807300e4047c587011f2304047c8b7011f231c047c8c9011f2dec047cb79011f023c0b8c1a102e3302c0b8c0cb02e3308c0b8cc0902e31b040b8c09f02e3124c0b8c49502e330640b8c171064f0174193c68d064f0734193c29d043505c66048171983205c660581718dce05c60c284ea8073161c01cc8c1007322dc01cc8c70073232401ccb7b00732de401cc08f007311d401c40d9927616ca01cc1db0073068401ccc230073130401cc0d90073061401cc0b100730b6c01cc03902e31b040b8c09f098d035e2ca86b6814f12e4197408f983a023e611808f81ae023e04780a7814e05c66058171819605c60b88327984a0c9e27a86e282e318c461140a7997a029e31f82a4811f308c047c0d7011f1e9c047c0a7011f1ea4047c797011f32f4047c1a1011f258c047c08f02e318c4612408f9846023e318808f9846023e2f9808f853e023e605808f8196023e0478171971a05c61458171967605c659c81718fe605c66048171864e05c604a8171884605c6437817180ba05c637381718dda05c660c8171892a05c62de81718b2a05c629b8171880605c62d9817182e2191a193c185064f0c9c13c408f9816023e14f808f811e0e4e59d8393963e0e4e59c83938fe60e4e60483938726176e13a81cc8727032c1c9cc23072702541c9c15d0727108c1c9c05d07271b9c1c9cc1907271c941c9c495072716f41c9c59507270e4c2edc2f50bb70cfc2edc2ad0bb7093419944239036108e0e6821a811f0a7c047cc0b011f032c047c5f3011f097c047c4b9011f2e24047c08f0847108c2edc15d0bb702542edcc230bb713042edcc090bb710ac2edcc190bb71c942edc4950bb7201c2edc5bd0bb716542edc3930bb70bd42edc2ad065d023e605808f8196023e345808f830a023e275808f811e176e08f85db9036176e14f85db90aa176e2ed81cc903b0e7c19845db85b6176e18e827e81af18fc60940a78342029e3d380a79816029e06580a782f6029e61180a78d16029e3f680a78926029e06b80a7823e029e03486ba806301a4018c6110063029c018c031023d029e03480a78c22029e08f80a7814e176a2dfc6250b7f12342df481b80ce206e40d8c188fe70a7c3f94817902e303a40dc0691037016440dc5050a71205e39b858a8fe713043f9c1db04e9185602c86158a0a18522d2cc250b4b16943f9cc290fe72a7435f47c182521f0605080368037006c73b47b5803639d2012c0250f810b0616087b5855a23320d0c1a118150036224800c8ec71d8c605471792861c5a099c13318111d2e43e87f28e87032c3a543cb8796308a1b6c63306d91bd63da8c0a85530aa43a1405d8d060172138c27118451aee04586f48c3f2cb430f422b8fa608aa06bc0d70d751d6e3ad8c0a8b9f173c30248158aea0cc2409c5990405204644d88cc901f0bec2de480d94361db23f8c21d0fe30bec25347c59f721f167dd87c58fe23ed23afc5bd0ebf0bec10e43378bc20cde2338337866e1d7e3e2875f981e1d7e780875f815a1d7e329875f841e1d7e330875f84d21d7e335875f850e) (ReplayFast.packedGroup 6 0x2f1402acb7d0d7101361ea81a2805b0d14016c375005b3074016c7a7005b212c016cc19005b1bfc016c70f005b32dc016c70d005b3024016c6fd005b033c016c6db005b1f14016cc25005b2124016cbc9005b2f14016c72f005b22cc016c3c9005b2f14016c859005b303c016cbc9005b12e4016cc09005b022c016c2a1005b15b4016c56b005b042c016c543005b159c016c523005b00b4026c7b7009b080c026c04d00ab0154230c72908c3142c230c461066121662c9845e90930a8442447c585421f1236dc3750db7307436dc7a70db7212c36dcc190db71bfc36dc70f0db732dc36dc70d0db7302436dc6fd0db7033c36dc3850db71b1436dc29f0db7138436dc7c50db7309436dc8490db72f2436dc4b90db71cbc36dc3c90db715b436dc56b0db7150c36dc10b0db70a7c36dcc090db7022c36dc5670db7148c36dc2030db700b436dc04d0db7015436dc50b0db70cc436dc8750db7200436d402d805a3022424c3e510932ce4424c5731093159c41bc08b04e91f1660e87c587b21f1626487c58d621f165e487c587921c0237ecc1d0dfb1bf43e2cc050e7f308c39fc63f18251bf661186fd868a1bf660e86fd8c7e1bf631886fd98261bf661286fd8f4e1bf61ec86fd870a1bf642586fd89921bf638886fd8d621bf614f86fd97921bf63f986fd87921bf61f286fd96721bf629686fd8ae21bf627b86fd81c61bf604588608a1f077c13a44c9983a13265c584c98a1e1c42093c12718510eae48788d287030f54414437586ea0e061ae8381983a0e061ba83818e1e0e0637f838198020e0641b838186a2304a1bacc1d06eb30041bac3ab06eb32dc1bac70f06eb1bfc1bac73f06eb30941bac37507030d941c0cc1307030e04362403380661322348c0330f89105642c8414866f1bf419bc859066f00cc19bc849066d1196019846590921192125c6fd04972164125c0330495098642c826084d32164134400b8066002a186c0330619091637e824590b2091217ec03305f9099e37e826790b2099a179c85905e71bf417942638dfa098e42c82628cbb00cc32e42cd8dfa0b3200cc0190d231bf4348468f8dfa1a3e00c868e910f1bf476b488580663e4243fc8492005006e00d8e8e804b009472d487b80363a4243cc6fd1db521de37e8ede90e300cc7c9486d80663e52435c849200921a6424900690cf009472c486596fa21962be88d28e7f307439fca230e7d21767ec885c90c70714431c1d90405138e60e84e389c6218e20488638402218e53483bc90c309d4430c1df073d20de60e8837944620de3d388378e5e1dea1d5c3ab18391d160e7821a8e5f1ac4397c1890e5f06a410043ab87561cbe603872f94461cbe3a2872e8ef72cac3f543ab87561dee609877b983a1dee511877b8e1e1dee37f877b98021dee39f877b984a1dee3198c228e7f0f6439fc77b0e7f1cfc35743ab98260eae0cf83aa8ef730743bdcbfb0ef50d9e25f84d0829b21240a6cfad029b3ea40a6cfc3029b3f5c0a6c679029b00040a6c14d06cf0d9c41bd005106f105c41b485f887e217e22484dc885301cc21442c9874a018208ec019023b009408ec01b023b00cc08ec859023b1bf408ece8f023b171c08ecedf023b3bdc08ec5e1023b119c08ec415023b396c08ece71023b3a2c08ec5c3023b3b6c08ecef3023b196408ec663023b19bc08ecf95023b395408ece6d023b3a1c08ec5bb023b3b5c08eceef023b195408ec661023b19ac08ecf93023b1e0408ec691023b199408ec00b023b1a5408ecc09023b083c08ec269023b0c6c08ec469023b0b3408ec529023b197c08ec667023b3e4408ecfa9023b3ef408ecfd9023b000408ec3c1023b3ee408ecfa3023b0bf408ec013023b15bc08ec2c90239023e0d0808f8f4e023e148808e90bb3ee41e0c84907811fa604982788f6b0d5c3dac1cd103d0d6e2d4835a87f300941fcc85907f31bf41fcc03307f321241fcce5907f339c41fcce8b07f3170c1fccedb07f33bcc1fcc65307f30bdc1fcc46707f310541fcce5507f339b41fcce8707f316ec1fcced707f33bbc1fcc64907f30d1c1fcc66b07f33e4c1fccf2907f305041fcc65f07f3083c1fcc66707f309a41fccf9107f30c6c1fccfa907f311a41fccfbd07f30b341fccfd907f313641fcc00107f315bc1fcc2fd07f33ee41e0cfd50fd10ade15b83c1826e0cba07ec0fd181d0d8e1fc8c188033006c00cc2370031006e012801b80360d8e72c836386c60f0660781f486c700941b1c01b06c739641b1c7b506c7153c732403380660d8e60c836386c60f061e08c1a80333a3c00c44db89b6304a42dc81910b701a410d4025804a216670a88598342384a429c2f710a7119c429c30f10a737a4429c141041d132642484c98dfa132677384c99d0e132617084c99db6132677984c98ca6132633084c98cd613267c984c986ce13267c884c98cce132632f84c988d2132632484c985be1322287ca6904010f0628783c187823022096c12d03fd116622c85ac90a32c843f0cb93179107ee0fe81fb83f61462394cc0f0e530a14394c3830e531ca43f045078f86141a427d043109f1024822484d85c2213611b8e868f033eb43c0cfc10f033f0c3c0cfb30f031e047d343998b220e62425cc1d109729dc21a472997161ca23efc533073d0fee0e383fb83ba0fee21c85728187)))) (q (q (q (ReplayFast.packedGroup 6 0x306c02bcc1d00af304c02bc7a700af302402bc3b700af0ff402bc52500af18e402bc3ed00af0d7402bc60d00af077c02b43fd98260ff6603880880af306c02bcc1d00af1e9c02bc56b00af11bc02b43ed98360fb660e83ed98120fb61db83ed98260fb643a8848851b3024146c3ed051b0a7414643ed98260fb643a8848876f303c1dbc29d076f304c1dbcc1d076f1e9c1dbc28d076f18e41dbc47b076f14941dbc56b076f0edc02bcc2500af2ffc02bc3d900ad0ede2c983b7905e0da62bc85c086ab1e9c23d428d86ba0a360e7860c805732dc015c02b051b0a7c146cc1d03cb176c60941c583ca304a015c02b038b304c0e2c70d038b30240e2c02d038b306c0e2c08d038b32dc0e2c0cf038b0714146cc03051b3074146c7a7051b073c146c369051b3064146ca27051b29dc15941e98a3a07a629986d2838b304c0e2cc1b038b30740e2c7a7038b1b1c0e2cc25038b30740e2c52b038b18c40e2cc05038907965fc84368057304c015c70d00573024015c02d0057306c015c08d005732dc015c70f00571bfc015c0cf00573074015c7a700573014015c38500570a7c015c02b03cb0d140f2c499039d00ae609802b983a00ae3d3802b980a00ae1c2802b853e00ae604802b983600ae43a802b805607961ec81e580ae079638581e58eca07963f981e58de6079660c81e598720a3202bcc1d00af0f2402bc44300af017c1de402b982600ae60e802b8f4e00ae602802b870a00ae14f802b90fa00ae01580579812015e612805786aa015e1a2805789a2015e09780578276015a00ac54d002b11b400ac015184d015e43e80578c62015e43a8057853e015e36d8057876e015e28a80579922015e29080578ee2015e2b680578082015e0f2805783d2015e2a58056876f15cc1bac46d06eb016410d43558c620d5660e8355980a0d560b4835582a20d560e2835587ca0d5664883558a420d565e483558b420d5625c804a838b30740e2c473038b179402fca77183100ae60e802b980a00ae3d3802b981200ae046802b8f4200ae015805f984a017e1ec805f8e16017e358805f8eca017e3f9805f8792017e60c805f876e0fb2015cc1d00573014015cc0900570234015c6310057017c015cc9100571484015c41f00571684015c1c500570164015405f8a5e1792016c05f005b067c016c375005b00b41aac05f06ab0d541fe437580be0dd6150837489873094261cbf70b6512863f984a686eb017c1bac19f06e9012e196804b80960cba1bac02d06eb017c1bac35506eb19441bac02d06eb17f41bac60106eb30741bac3750943017c250c63d09433014250c36b0bc9088614f838483ef30740fbca770d6907ae04584a081af0bf406bcfbf01af1a4406bcfd901af00041e0405f9826017e02f80d7984a035e5fc80d7805a035e1ba80d7996e035e38780d78dfe035e60e80d78f4e035e1ec80d78e16035e1c280d78d62035e3f980d7853e035e1e480d79846035e31c80d78b72035e2fc856a80bf00b402fc37500bf18b402fcc1300bf1c3402fcc0900bf32dc02fcc1d00bf1e9c02fcc0500bf0e1402fc29f00bf180c02fc05f01af149c287405f9826017e65b805f983a017e3d3805f980a017e362805f8c5a017e59c805f81ae017e02f8c2281af12e406bc4ad01af2f3c06bc859181d017e386805f9812017e609805f983a017e602805f8f4e017e425805f9832017e65b805f870a017e43a805f80be035e59c80d7853e035e36280d78c5a035e38780d78dfe035e0fb80d78bca035e3a580d78ae6035e3f980d78e76035e53480d78792035e23680d789e6035e10080d78e5e035e27180d78986035e11080d78b9a035e5e780d78ff6035e21c80d783d6035e45980d683ef304c0fbc4e103ef18b40fbc51f03ef144c0fbc88d03ef303c0fbc93503ef1fe40fbc1f7111f0714447c2210093011c024c0490661180e60e8603980a180e301888f8bfe223e2f2888f8fe616e2287c08b0a1f143c23744a1853a1282446c58d0da520be36d882f905e15ca444c13b184d19d633a887e837f162c0dfc1bf0759050e5c5814288b311642b048618cd621c242eca7710bb286c56245db8f4e176a42ccc2310b3164c22f41399ba204e609c8dce9093304c424cc05082511962b7841788ca105e17e8417882e21267df885c802b005460447c58b76221a3dbcbf90f6f2e345e544f38b26129a0fbc1f709e7163c101446f89e611ba027c6671109005602780158442005600a80348e530e7c40a41c9873e072602a81c98392142a37ec2bd00a91b6e11186db9872087202ac39f00ab080c02ac51704f100b660e802d805a01566028055982601561a880548acf04bc0c24055805a0152019cee700670bdc019c46700671054019c025006739c4019c87b00673954019ce6d00673a34019c2eb006721dc019cef700670064019c65700670d3c019c65d00673ca4019c141006708dc019c6630067083c019c66f006709a4019c86d00670c6c019c695006511861a1846189b2118611b818f88d20b3202acc1d00ab2fdc02acc2500ab301402acc1300ab308c02ac365031d00b6611802d805a0156609805586a20156016805580aa11860d0876080ab00b402acc1300ab1bfc02ac70f00ab32dc02ac70d00ab302402ac37500ab1bf402ac84b00ab306402ac7c500ab309402ac84900ab) (ReplayFast.packedGroup 6 0xbec09143ed983a0fb61ec8764878f06841e3cc25078f05e41e3c3c707db30241f6c7050e150f1e02c83c7839e086a0f8c59d0ce50526028814983e20872046cc1d011b02340a4c6391845023604681498702052631f8c22811b308c046c631011b3094046c741011b033c046c015011b1114046cfb3011b3064046d051011b18fc046cf5f011b304c046c463011b02340a4c1f5029302b40a4d093029336dc0a4d0b1029305241e3c177078f0fcc1e3ca67078f208c1e3c125078f30241e3cdeb078f1c141e3c49d078f0f641e3c02b078f00141e3c327078f2e2c1e3cb7d078f23241e3c401078f1d541e3c3e5078f16f41e3c55b078f16541e3c301078f0bec1e3c403078f3c041e3c223078f24ec1e3c345078f0f1c1f6c4bb07db1d6c1f6c17b07db11e41f6c48f07db106c2b843c7a1820f1e73283c798360f1e7ef83c78db20f1e01983c781721a620a4c0cf029300540a4c445029330640a4c631029330940a4c08d029305241e3cc09078f0d141e3c705078f1c641e3c3d9078f0fb41e3c17b078f024c1e3c3c70d5d10065be8401976e100620085bc87db00541f6c0cf07db1abc1f6ca1b07db306c1f6c4b507db12ec1f6c75b07db1d54237414980b205260e7821a828b13840a2c307057d023604681458c72308a046cc1d011b303c046c015011b033c046c4e3011b3094046cbf7011b308c046c63f011b1114046cc13011b3064046c8f9011b250c046c6c5011b02340a2c177028b0fcc0a2ccd5028b299c0a2caad028b208c0a2cc09028b1c140a2c76d028b00ac0a2cb8b028b2df40a1c4cb08050236607808d802a0236271808d9846023631f808d9826023647c808d984a02365fb808d92860236067808d888a023660c808d8a2602361a2808d811a050e1f28143864e050e5e281439792050e5be814382f2050e459814396f2050e5c481438d16050e0d181438e5a050e36d81439812050e382814387b2050e29081438eda050e100814397a6050e50d8143902e050e60d814387da0492046c0cf011b0054046c445011b3064046cc25011b2fdc046c44b011b0524046cc09011b0164046c6db011b02340a1c1eb0287086c0a1cc1b028707640a1c4110287050c0a2ca1b028b05143bb4149819e052600a8149888a052660c8149984a05265fb8149981e052638281498e3205261ec81498a42052635781498792052650d81498ae2052660d81498aa605262a881498eb605266268149855205262378149825e052609d8149802e309a0a2cc0f028b05140a4c1490933126427cc4f90a3f2de420e4513868a144e00a8513981e144e27185139846144e31f85139826144e612851397ee144e47c85139286144e06785138302144e0bd85138a3e144e60485138e0a144e38c851388de144e09285138a2614961f28525864e149610085259702149640b852591662f12289c7050a271c64289cc0f0a273094289cbf70a270f64289c5210a27033c289c0150a271114289cc190a27144c292c3c90a4b286c292c5710a4b306c247c46f091f04bc247c017091d148661285218a02148635f8521971614865c082008a3f208c2374513984a144e5fb85138e0a144e38c851387b21aba271c631184513464c484d18d9a134635384d183220802259cc23096711bc259c4b309d512be049817a89331c1424cc1bb09330754604441f89ea107e2ba88d2802f014400bc123002f005c10e40838106107e613841f827613521dacc19076b107c1dac067076b0ed4020448f8aa2123e2a98082811b1d6c046c08d091f11b4247c4b502f511be246846f892613aa236c82308db0164236c4930f81112e0e9844b995e112a20fcc19083f019c38343fd8ae60ff61f28834805700ac10043ed819e0fb6249875c874f15341d3c54b0105039e6ce80e79b3e039e3a980e781ce15fa1ccc0f50733000c427438198260e066028c1c86d3308c1b4c59306d30da436943678d3a0e020f7c1ef04450aae16684d8831f0c6c0c7c18f09b100d633b886a805b09a418d40159846005615580158e1a00566048015805a005606780158732005600a8035983600d60cf86f4802b1bfc00ac015006b309401ac70f006b0aac01ac399006b0d9c01acc1d006b18fc01ac2a7006b00d41d3c1a1074f1e9c1d3439986a20aaa00ac2ab002b00541b24367802a0d9e1558367983a0d9e5fb8367984a0d92155c2ab06cf00541b3cc1306cf13841b3ccb706cf1b141b3c7a718390aae60982ab980a3072146cb93095d005600a828d86a20a3631f828d85420a360cf83b080af309402bc5cb073100ee2478478806b307401ac70b006b29a401ac36b006b080401acb7d00572e2c5e5401d8b82007604884a6802b00b400acc1b002b00ac00ac70d002b302400ac015003b14d400ec35d03d5005602b80158056005665b8015983a00560f28015819e00563868015996e005601680159836005660e8015851a00561db8015984a0056604801586aa005629280158c7200560468015853e0056155801586ba00562b98015887e005622480158dea00561b3801588da005601d8015802a007600e803580b200d21dbcc13076f1e9c1dbcbff0ff1005600a8c0886ab0d546094057983a015e01680579836015e01580578e1a015e6048057996e015e38780578dfe015e1db805780ae0fb614f884880af)) (q (ReplayFast.packedGroup 6 0x99e72a82679ce6099e74582678b86099e43c82679df2099e6db8267867a099e13482678636099e73782679d0e099e2dd8267910e099e77a82678cb2099e33182678cde099e436826788d2099e16682679de2099e32a82678cc2099e335826790e2099e0a68267910a099e33382678cbe099e324826784ce0d860568efe831f09a40c7435b984a0d6e3188c2285a719e4169c37105a71df47e94245972a2f2a10ac869042b092c10ac245042b3eec10acfd5042b0d8410ac35b042b21ac10ac87f05a506960d28215842a1bba33bc0a90cef1bbc33bc0b70cef02bc0c040a9815219de05981808c97192c6074673891a1d52328cb8d179d18b63168c1c8c7b14742d7462d94ee13ea18ecb2b063b187c18ecc1b063b0c743ad45d98bb217ea1c9c29f072707a41c9460388ce10522edc6ab0bb732a435245b38e2e16ce08784e88b432cac41a458183560802155c4f5184907ae60d81eb96721dca07bc46901ef03dc06b408d811a07ae0f582ab9802307207bc2ab0add039e6ce80e79b3e039e07b80e683d707ac611453380b21d12251c1a10947067c36241eb8c7207aa21ec3490ee9102e4078122876708741d9cc71043d07ae04681eb802a07ae06781eb83d60ece0cf83b3833a0ece0cc83b398260ece25183b391f20ece61183b3981e0ece2d083b380ce0ece24a83b382460ece07983b381ca0ece1d9840b9656102e60d840b9042102e22080708767128c1d9c8bd178901c660d807181da01c66118071892a01c603380718b6601c6147807198e201c610f807185f601c62de80718a3a01c6395807180e20ece1d9840b8b02102e21e840b884e102e20584e88a3b14cc28ec51d09d116ce60d85b381da16ce03385b3843a16ce2bf85b383da16ce28e85b38e5616ce03885b3876616ce21e85b3884e102e2058c268b4302342d0c5690b4307ac2d0c4a30b4330642d0c8bd0b432f2c2d0c08d0b4330742d0c1a10b431d942d0c4fb0b4306a42d0c49d0b431c142d0cc090b4301642d0c1cf043515fe10e857f843615fe0e884e88a6b0d5c3cf44a3811a128e0f584a38d1a128e5b784a3978a128e0f584a38342128e00a84a3833e128e36284a39826128e1d084a3819e128e5be84a39846128e251853580ce14d624a85358fea14d610e85358b7a14d6651853585f61eaa251c1eb0947067c251c1a10947304c251cc1d09470234251c68d09473064251c53509471d94251c4fb09470d14251c3f309472cac251cc1b0947024c251c3e50947308c251c17909472df4251c4a30aff30242bfc7050aff0f642bfcc250aff328c2de4535811a14d60f58535983a14d660c8535944e14d60cf8535834214d6611853596fa14d629a857f984a15fe651857f8b7a15fe1f986a88a6b306429ac6c50a6b2f24271cbdb0ec907ae61181eb811a07ae00a81eb819e07ae22281eb983207ae0f584e3917a138e29a84e38c66138e61284e3983a138e51384e38532138e271857f981215fe5e5857f8e0a15fe38c857f97161db229ac08d0a6b07ac29acc130a6b23e429acc0f0a6b22f429acbc50a6b2cac29acc1b0a6b024c29ac0150a6b033c29745258e5e2f2a0f5c08d03d707ac292cc0f0a4b149429acb2b0a6b306c29ac0930a6b005429ac0cf0a5d14965e285258c7e149660e85258a4a14d63188c248a4b07ac292cc0f0a4b149429ac08d0a6b2cac29acc1b0a6b208429ac0cf0a6b0054297c7a10a5f0d14297c4bb0a5f12d4297c1850a5f11bc3aa4525864e14960678525802a14962228525983214960468525944e14960bc85258a3e149614f852589c6149660485258e0a1db228fc2a50a3f05e428fc0150a3f0c9c28fc0cf0a3f111428fcc190a3f2f2428fc76d0a3f2f6c28fc7050a3f1abc28fcc090a3f0fcc41141eb83d6147e609851f86a21daa0f5c63f03d707ac60e4513944e144e3ad8513830a13e660d84f99656188208ecfb3023b306408ecdb7023b399408ec0ad023b07d408e44e380b2138e0e7821a83d702340f5c56503d718c40f5cc2503d7250c0f5c2a503d721f40f5cb6f03d72d940f5cbc503d705e40f5c49903d71c140f5cc0903d5126661283c787b21482046c29d01190e06392838181ca1d1a177c12505df16d418341eb868a07aa046c08d05df18e4611408d9846023600a808d811a0bbe0cf82ef87020bbe0d082ef819e0bbe31882ef984a0bbe1e382ef89960bbe60782ef89320bbe60c82ef87d20bbe03382ef892a0bbe3fa82ef843a0bbe17182ef85f60bbe17784e383e6138e2de84e381ba138e3a784e39796138e25c84e3868a2072265cc130997250c265c8f90d8912660468499833e12661c084998c62126661284998342126624c84cb82ee132e26583ec89331264265c70509973024265c0590997073c10d4499811a12660cf84998702126624c84cb8e32132e60484cb80b2132e0e7821a8933068424cc63109331c2c6124303860612666418304891f0874247c10306150f1e61283c7802a0f1e0cf83c787020f1e60983c783420f1e06783c796fa0f1e45e83c78d8a0f1e4a183c7981e0f1e1e3848f9832123e033848f892a123e3af87f4878f00541e3c19f078f304c1e3cc25078f250c1e3cc0f078f05e41e3cb7d078f06841e3c0cf078f0f1c247c3f3091f16f4247c3ed091f1c14247cc0908970164225c6db0837) (ReplayFast.packedGroup 6 0xeee7ce8337866e19fa0a2cc23028b303c0a2c0cf028b0d6c0a2c567028b07c40a2c345028b05141ddc5bd077716641ddc63907770df41ddc1b307772f241ddc523077712e437e42ef9ebe0bbe46482ef9dce0bbe00c82ef86b60bbe0ad82ef83420bbe2b382ef89960bbe78082ef811a0bbe3dc82ef9e520bbe32d82ef8cba0bbe60982ef917a0bbe1c282ef90ea0bbe74a82ef846e0bbe00d82ef8b8e0bbe43b82ef9dee0bbe32b82ef8cc60bbe33782ef90da0bbe6db82ef981e0bbe05682ef90a60bbe20a82ef804a0bbe0a082ef841e0bbe6f582ef84d20bbe14382ef9ce60bbe35182ef9d1a0bbe42682ef90f20bbe77982ef8ca60bbe33082ef8cd60bbe43882ef9f5a0bbe33882ef9d0e0bbe2dd82ef910e0bbe77782ef8c920bbe32f82ef8cce0bbe44282ef98460bbe40482ef8c720bbe1a282efa1820bbe31882efa1260bbe1d082ef8d8a0bbe60e82ef82f20bbe5be82efa1620bbe23182ef819e0bbe1f282ef83660bbe04582ef90420bbe60482ef98360bbe7ef82ef8e0a0bbe38882ef87b20bbe1f982ef8d620bbe3b282ef93c60bbe60c82ef9f9615420d9c35b0367159c0d9c3450367308c0d9cc0f036707c40d9cc1d036706640d9c1a10367033c0d9c279036709d40d9c22d036708cc0d9c229036705140d9c5bd036716640d9c39f0367077c0d9c0df036730240d9c70503670f640d9c6b103671d940d9c3c9036730640d9c07707ed05166078145983a05160d0814587e6051624a81458b6a05162378145820a051623b8145983205160be8145828a06ce50d879a8307304c0c1c8750549056e0bc815b9826056e1ad815b8ace056e046815b917a056e459815b96f2056e377815b82b6060e60781839286060e0c181b3864e06ce5e481b3834606ce5c483d48307056c0c1c35b0307159c0c1c08d0307303c0c1cc13030722f40c1c94303070a940c1cc23030718c40c1c3450307220c0c1cb79030722cc0c1c8bd03072df40c1c0cf03071a2c0c1c1b30307022c0c1c8210307060c60d41b3981e06ce4a181b3984606ce3d081b3830a06ce23781b3884606ce2de81b3983606ce2ca81b3963e03f20adc6ef02b7304c0adc8bd02b72df40adcc2302b70d6c0adc56702b702340adc0cf02b730740adc15b036706cc177c29f05df21d4177c52f05df2f24177c28b05df12e4177c2ef077702541ddc08b077730241ddc42b0777306422242ef819e0bbe61182ef868a0bbe5be82ef8d160bbe3d082ef830a0bbe23782ef89d60bbe08f82ef824a0bbe2de82ef812e0bbe2cc82ef85ea0bbe15e82ef80aa0bbe29182ef8876085a0d9c35b0367159c0d9cc23036730740d9c0cf03671a2c0d9c2a5036707140d9c3cf03672f240d9c4b903672f6c0d9c345036714bc0d9cc1b03671a940d9c125036716f40d9c59903670ba40d9c331036717ec0d9c39f0367148c0d9c1b305df0254177c08b05df0934177cc0905df10ec177c42b05df0eec60c41b38a4606ce61181b3819e06ce04681b38f4206ce04b81b3887606ce12881b282b7308c0adc51f02b718c40adcb7d02b7304c0adc35b02b7159c0adc08d02b7033c0adc3e502b7056c177c29f05df21d4177c34505df14bc177cc1b05df060c177c08b05df13dc177c18505df09d4177c46f05df077c177c5bd05df16641cf41839102060e4378183853e060e5db818387ca060e60e818396f2060e461818382f2060e5be81839846060e06781839812060e382818380ba060e1ec81838d4a060e20081838b7a060e2ca81838806060e4a4818392c6060e35881838792060e2eb818388fe15c20adc3e502b70d6c0adcc2302b730740adc56702b718c40adc0cf02b72df40adc68b02b7304c0adc8bd02b705e40adc08d02b70e140adc2a502b707140adc3cf02b7056c0c1c7a90307250c0c1c94703070bbc0c1c345030714bc0c1cc1b03072ce40c1c18307eb06cc1fac08b07eb05741facc0907eb1c141fac3d907eb1a941fac12507eb16f41fac59907eb0ba41fac32f07eb0ccc1fac0af07eb0e7c1fac24d07eb07fc117c097087506ce1a281b3830a06ce23781b3823e06ce14e81b3842e09d20c1cc1b03072c7c0c1c345030730740c1c0cf03072df40c1c68b03072de40c1c8c3030722f40c1c1790307308c0c1c7a10307060c0d9c3f503671c6c0d9c0950367022c0d9c46f03670f640d9c479036730240d9c4010367265c0d9c05d036719a40d9c167036720a40d9c1b3045f1114117c209045f3064117c5d7045f185c117c76d045f272411742ef81ca0bbe15f82ee8a3f307428fc0cf0a3f0d6c28fc5670a3f308c28fc6f30a3f304c28fc8bd0a3f023428fc8830a3f1bbc28fc52f0a3f306c28fca230a3d1bce59586f3983614be049852e8ddf18e461146d990ea1a32363c3c90d5d1ad61a286b582761ad611983328aa31a042a8c5ad0aa330742a8c7410aa341442a8c19d0aa305342a8c67f0aa302e42a8d08b0aa342242a8c5490aa3154435ac5530d6b1fd435ac6990d6b188c2cd46ab97321e8a0c1c1810307312c0c146a5983a1a961f986a5892a1a9642186ae8baf30242ebc9f10baf27cc2ebca150baf185c33443bf83be0efa2b3cbf90e7d0cf61cf833d867a080a1b0c1990acd0cf62eb833083b7076c41b42678036099e2e3826790ee099e43382678bc2099e2338267882a))) (q (q (ReplayFast.packedGroup 6 0x138a0b8c48d02e1159e3558c2486c30d8460544f389e6308a2acc8fd10010b261ad82c88aa3230441c445187921142207cb7d081d0c0e1818c0e877f148c1df4089833a0222061cb27018514be14f885a88cf2df436044478f3a30621cac4e107290e4e0e6839386ae0e4a169c4e105a71c5c169c447060d08567948215803608562e3821590ee085677b8215828208562f0821588ce085620a8215804a085672a82159ce6085674582158b86085643c82159de6085632c82158cc60856337821590da085673682159d0e08562dd8215910e085677782158caa085633082158cd6085643882159f5a08567e082158c92085632f82158cce085644282159f5208567de82159fb2085616982158032085633282158cba085634a8215800208561fc8215842a14be200884e8a3f055c376450d8bba0caa27bc64d0dd913d629f820285bf0b7c443447b86b611ee5c68bc888471d6c211c42302f504d62e681358d6204d62818135840204d65508135953a04d609a864288ef0f642ac4167976e059e58f816782ce14621e8cc2507a31c841e8c50d07a30f641e844658cf221a2219c66f10d906360c68c228863212c60d44018c9e30221fbc40d02990fd62c6821a8753303c1d4c4e907531e44101438181e61d9a0ebc07b03af019c0ebc38103af02fc21941c383ae070e0e183a989ea0ea660783a989c20ea61d483f586620fd620c85b287df29bc3a440018cfa000600083ef8efa3f5a03ecc5b081501ee03d807d80fa0fbe066874687771ccc604437d8ea60df6100837d9b3a0df639b8d9e86b718dc1adc56718490bbe1bc81968553304c154c7a70553241c23d42179276085e1a0821789ea085e2708217981e085e2d882178b0a085e2c182178e2e085e183821787de085e27481b38bba111a044c0890551068e60981a391f210c20c6c5970b7905e639386dc82ef11bc0c2408d802a0236611808d8c7e02320a2c495028b11bc0a2c5131831029e00d80a78b8e029e43b80a79dee029e00c80a78cae029e1a780a78cba029e43380a78bc2029e23380a7882a029e72a80a79ce6029e74580a78b86029e43c80a79de6029e32980a78cc2029e33580a790e2029e7d680a78ce2029e73680a79d0e029e2dd80a7910e029e77780a78c92029e32f80a78cce029e44280a79f52029e0a680a79f86029e06b80a78ade029e26c80a7859a029e23480a78636029e13480a7841e029e6ce80a79b3e029e39880a78e6a1bc204ccb1f01332cc4104408d86b602362b3808d813202360d0808d811a029e2658c0e811b0d6c046c567011b0234053cc13014f0264053c345014f0684053c7b9014f2414053c145014f308c053c4a3014f0df4053c639014f05dc053c14f014f022c053cc09014f1f44053cbcb014f107c0534177984605de04c8177834205de1ad81778ace05de0468177901205de31c8177982605de4828177894605de1be8177899605de1d0817782f205de1a281778f7205de0ce8177828a05de5e58177978a05de25c817797b605de1f28177857a05de3b281778d5a05de0f0817784f205de13a817782ee06361f9818d883e0636119818d8452063603b818d836606362cd818d8b620c1a0bcc90502f321d43464099982602660468099920a02660a28099984602661ad80998ace02660678099813205e66078179928605e60bc818d854a063614f818d9106063631c818d8c62063660e818d906a06365e5818d83c606361f2818d9716063610b818d811606361ce818d981206361ea818d8e0a063638c818d834606361ec818d8402063624c818d912a063623f818d841206362b8818d831a1b1a10bc3e5042f0d1410bcc23042f061410bc275042f11bc10bc11f042d062e232867e82f3304c0bcc90502f321d41524099828a0266611809986b602662b38099819e026629780999836026604c8179811605e660481798e0a05e638c81798c7205e65e58179971605e60ad8179983211120adc80d183902660678099984602661ad80998ace02661a28099811a02660a280998f4202660c280998be6026609f8099826e026623780998e9e02665e58099978a02660ad809983fe026608f8099824a026625c809987ca026604c8179812e05e62de81798b3205e617a817985d205e61988179873e05e621d821682b701e433941459ebe0516046814582b605160d0814586b605162b381458f72051679481458996051678081459192051677381459826051645e8145870a051643a81459d2a051611b8145803605162e3814590ee051677b81458cae051633181458cde051643681459b6e05166078145815a05164298145882a05160128145a162051661181459012051631c8145a182051623181458c62051634081458b5a05160a08145841e051600c81458cb6051632e8145a12605161d081458d8a051660e81458e820516828814582f205165be81459bd605161348145850e051635181459ce605167468145909a0516743814590f205162dd81459de6051644381458ca6051677781458cc2051632481458cd6051632f814590e2051633381459f5a051644281458ce205167d481459f8605161778145864e05160a2818b812a062e045818b9042062e604818b9fbe062e382818b84be062e33e818b8e16062e100818b8856062e5ec818b83160eee7da83bba116) (ReplayFast.packedGroup 6 0x26004812682bf17642434127892a049e22281278da2049e03381278a82049e2f18127819e049e36081278242049e604812796fa049e02b812785ae049e46581278fa2209202bc90500af23e402bc3b300af0bec6074009983200260048057944e3072004c58100132dec004c0570013308c004cc190013119c004c0c900133024004c0c300130334004c0cb0013033c004cc030013057c004c11100131234004c48700130014004c12700132c04004caf500131634004c3b3001303c4004c19100130a74004c6910013086c004c8d500131a64004c0090a37082428dc8a10a37225428dc76d0a37303c28dc859184906465808191876606465be8191907606462c6819191f20646607819190b20646178819185ca064614e819196c2064610d8191890a06460e88042824f3064093c621024f146c093c29d024f0014093cb7b024f300c093c6af024f1414093c191024f0804093c16f024f3074093cc19024f13f4093c7a9024f030c093c691024f2354093c8a1024f225c093cc0f024f2164093c46f024f3094093c4d5024f120c093c1270d3b21cc5bb469183a61a463e8821a8a37300c28dc6af0a37141428dc16f0a37307428dcc190a3713f428dc7a90a372df428dc9050a3723e428dc96b0a37303c28dcb770a37216428dc29d0a37309428dc57f0a372d3428dc6a10a37049c28d415f8b02057e5be86c0824f3064093c4b5024f306c093c42b024f13f4093c6af024f2624093c6b3024f057c093458180ae160660c858188ce16062c0869180fe1a46066869198061a465e28691896e1a46310869189aa13aa306c6c10c1b129c306c5f90c1b15e4306c5990c1b0ebc306c6430c1b074c16045a78d82169e25385a78bf2169e2bc85a78b32169e13c839e8b03308c2c0c4670b03015c2c0cc190b03300c2c0cbcf0b032f142c0c4870b0309042c0c0c90b0330242c0c0cb0b03033c2c0c29d0b031a442c0cc0f0b0323e42c0c8d10b030b5c2c0c8970b0318342c0cc1b0b03140c2c0c5a70b011a4624686918b3a129a02bcc1900af1b2c02bcc2300af015c23345db8582190a2dfc3ef0b7f08042dfc5e70b7f08242dfc8a1119914162ed8c18897b0b5c25ec29d0c35015e34880579656015e60d80578126015e60c8057819e015e0658057817e015e06480579812015e2df805789aa015e60e80579806015e35780578d3a015e25e80578a0a015e60780579786015e468805787de015e16b8057912e015e30d80578812015e1ec80578722015a34ec0cd09d51a46595869198361a46049869198321a46067869181961a4605f8691819a1a46064869198121a462df869189aa1a4647c8691981e1a4625e84ea8d032104100467d8bce19f640882088b7f2cac2dfcc1b0b7f300c2dfc7cd0b7f12fc2dfc4410b7f30742dfc6af0a0b0904282cc030a0b12f4282cc0f0a0b23e4282c5050b7f2df404f450597961416468850587de14160d48504897b123425ec59d094d119e60c84678cfa119e23384bd812612f63338c1c88cf05ec233cc2308cf12f4233c4670b7f30740a244bd8cfa12f660184bd978a12f633584bd983a12f625e85bf8b7e1a0628984ea8cfb2cac33ecc1b0cfb024c33ec75b0cfb05ec33ec4bb0cfb03ec2754605978a18165e78605897218122abc5570cfb0a7433ec06b0ae519e6033811e8ce732bc468466f88d61a62335c5fd1789141644b820081a3306c068c17b01a30254068c08b01a3141406846678116199e6048667812a10aa1ddc5e70775193e0d18c24884b306c212c6c90849031e07880c68c9b0be40214419894e106620c85728c8f0e7c323c82700a9190e2cc86438b3a190e1cf875886db0a641b640f78cfe03de13080f688b30714612431f8c0a0c7e18f827c8153116405440b9817202a22b0c5610151174634080a88ac7158c2e845d78ada175e2eb856a8c832e34320c93b0805175e291843888c7148c21d437387ca0dce595835b8b561b52008c2230023086c008c06d002102a61b980a986b6118a04ece8b05d5009672a8024806f02a401bc037013b02740ff45cf8b8e175a28dc51b0b9d16fe2df8c22850b149c3024181870a06064c18181850a060217ec2fd0d21116622c8c2487ef1bec1fbc20307ef0fdc33f4637892a1b0228ac1c70a2b0774118431d83420c7227ac1a109eb051408f4181833e0ec2085c10b0081024608f8091814202460c08091812213aa013c545004f13d4013c027010511ce1ef8473983211ce24a847388e6145628a83b48c2f014408f44138826304a305c0df084d010e2ce80438b32010e27580438236010e0218332882721d420945dd886a30622ebc3c90d51111e34e8447888e175e33485d782de185a2e3c6410c1508c611885c7887212622e1c3e50fd516ee0c285bb8ea21e8227ac54509eb309c27ac54709e9142e1cf850a8b670fcc2d9c6a50b672ac43ca458d96fa170204ec09d02490bae43d82ea8037006c2c6459790f61632012c0251ce50c6e0128e70850f219c738426984d20a1a130c2610635093e127888486e30dc4434425584aa21b2129c25310e10bae17588768b1b171c43b42e185c221e220ac5c310f10c3e1878414826b2fdc09a423f87c608fa0a2c3450289020e0418c0a8a27144c605431d863a302a27dc4fb0c8d070e4a181c28993337c26444e397a2)) (q (ReplayFast.packedGroup 6 0x9240accc2502b30dec0acc62b02b318cc0acc2a702b305f40acc1590597137c165cbc905972df4165c4b905970cb4165c79905971b24165cc1b059707c422042a791f20a9e15282a791be2352124cc5b04930a9c124c46704910a9e31f809084930244124c08d04930d14124cb2d049321f4124cc030493068c124c2a704931384124c17d049317cc124c15904932f24124c4b904930cbc124c32d04931394124c24905970944165c9050597257c165c3e90597138c60c417d819a05f662d817d812205f6046817d868a05f60be82cb89ca0b2e16082cb920a0b2e5be82cb843e0b2e0f884ea854f3074153c2a9054f0334153c0bf054f0244153c08d054f2cb4153c87d054f300c153c2a5054f2414153c2a705970b04165cb7d059707c4165c5bd059713ac165c2e50597087c165c3b30597110422742a7983a0a9e60182a7965a0a9e05f82a781220a9e1a282a7854e0b2e2f982cb82b20b2e26f82cb97920b2e5be82cb89720b2e0f882cb8b7a0b2e19782cb88820b2e17882cb889e0eca153c0c9054f3024153c0cd054f316c153cc1d054f0d14153c17d054f087c153c13f054f13ac153c315054f1a6c153c1d7054f1674153c121054f0c14153cc19054f0844153c20d054f18f40f5421f983a087e596821f868a087e26a821f84ca087e049821f84de087e227821a82fb05f40bfc381181d05f6066817d890e05f6275817d88ea05f612b817e81230a9c048c90701232414048c8f90123303c048c17d0123074c048c7d901233024048c05901230324048c21f01230244165c41b094d0246153809182fa02460e98091920a02466018091965a024648380918fb20246604809180b2024610f80919176024647c8091981e02461a280918b8e024624a80919832024604882cb834213f2048c0c9012304a4048c2fb01231704048c66b012105f6153817d980605f660e817d91f205f6607817d920e05f61a2817d90fa05f61aa817d834205f60cf817d98b605f6361817d881e05f6211817d8d8205f6253817d89e605f62ce817d984a05f6236817d82fa0b2e60c82cb80ce0b2e02b87f482fb30240becb2d02fb19ac0bec1eb02fb024c0bec17d05973024165c0c30597289c165c4b3059713ac165cbcd05970c9c165c58505972e24165cbd905972f6c165c69f05970ef4165c2cb095f1c1424e446d920e11b602c846d80ae048a211c35508470684211c5c708471254211c6e91831103e1aa840f8342103e0af840f8b8e103e24a840f8dd230621aac2a706ab300c1aacb2d06ab23e41aacc0f06ab0d141aac40f06ab0d54211c0cf08470334211c42308db1b04236c4a708db13cc236cc2508db2014236cbc508db15e4236c6510bb5108e1aa84238192108e6048423819a108e05f8423983a108e1a28423892a108e24684239832108e0f5842381261d8a1aac2a706ab241c1aac44506ab30641aacc1d06ab103c1aac34506ab02c41aacc0906ab07ac1aac355095d103e153840f983a103e47c840f981e103e483840f868a103e5be840f82be103e0f8840f8926103e24a840f9832103e058840f9812103e0f5840f8126103e211840f817e1d8a153c87d054f300c153c68d054f103c153c51b054f0d14153c2a708db178c236c74308db3024236c44508db3064236cc1d08db07ac236c09308db05ec1aac4bf09bd0a9e1a282a798060a9e60e82a786aa0a9e3d382a790660a9e27082a7854e0ec2058c08b01630324058c185016305ec058c0b108d9146e28d852196fa16e228dc87d0a37300c28dc68d081f0d14207cb2d081f124c207c495081f1234207c46f081f3074207c40f1831119e1a28467965a119e24a84679832119e2498467891a119e2378467983a103e289840f944e103e05f840f8192103e310840f8ec6103e0f58c0887570eac1524191824e06460c88c18818f031c36043f3824e0fce60c81919806064660e81918f4e18b20afcb7d0d81049e0048127824e308a068c6990f19002661180099832002600480d187e6034636580d181a2057e064815f9812057e061815f8196057e067815f9806057e360815f894e057e5be815f82be064647c81918fda0646468819182c2064644b81918322103e2c8840f983a103e612840f94de0e461ec839192860e4624185208323121c0c8c0050323127460e415f9846057e004815f87e6057e60c815f8d96057e068815f82be06460668191981e06462798191984a064660181918d820646402819196fa06460678191979e06465e28191971a064614e860c82bf308c0afcc1902bf00240afc3f302bf1b2c0afc0d102bf03340afc0cb02bf033c0afcc0302bf1b040afc4a702bf2df40afc19102bf303c0afc8f902bf103c0afc8d102bf186c0afc89902bf224c0afc29f02bf0a640afc39102bf068c0afcc2502bf16440af4191801206461f981919846064625381918b320642165cc09059726cc165c9bb05972bd4165c2090597179c165c8cd059705ac16541919656064660d8191812606461f28191853a064630d81918fd20646116819183a20152068c00901a3300c068c19101a30fcc068cc1901a31b04068cb7d01a319ac068c0d108cf024c0bd4191801206461f981918d820646595819198360646049819181f616ea010cc1b0043024c010c13f004300840c8c28f032308a43f440099846) (ReplayFast.packedGroup 6 0x11b62f3846d811a23520e2cc19038b13f40e2cc1d038b300c0e2cb79038b2dec0e2c19b038b30940e2c93b038b2e340e2c41b038b09c40e2cb7d038b00c40e2c46d038b02340e2c8d5038b071423bc5e308ef302423bc7c908ef120c23bc5370b79071660181c5983a07165bc81c596f607160cd81c5984a071649d81c5971a071620d81c588da071604681c58852071661181c588ee071623d81c5838a12be14f84af843612be088814488f70d4423dc29908f718ec23dc61b08f511de44184778c7e0a92236c27108db0244236c1270689066e611819b8c62066e0cd846d8b8e057a0cdcc23033718c40cd440f8882103e357836580060f62189cc23062712542de419b9846066e138819b881e066e601819b83360c4e36283138f4a117a0cdc365033702440cdc2710337049c0cdc35d0337308c0cdcb7b033730740cdcc030337258c0cdc4770337033c0cdc8b3033711140cdc8590337117c0cdc595033711b40cdc58b03371c740cdc1cf033730240cdcc190337289c0cdcb6f03372dcc0cdc3130337066c282446d90b211b62368c0e88ef117c23bc85908ef303c23bc46708db224c236c36508db220c236c29f08db0244236c27108db049c236c35d08db308c236cb7908db300c236c58708db2c6c3f0436584e20d966118365881e0d966018365854a0d963d2845e84e3300c138cc1d04e31e9c138c36504e33094138c4db04e30d44138cc2304e30054138cb7904e32dec138c93b04e32e34138c41b04e310a4138c49104e3186c138c27108db18ec23d442983a610a60e688d484e30244138c35104e32df4138c27103210d9661183658c620d966018365983a0d963d3836589220d96214836586a20d961d8836488cf074c233c1cd043d10a660e8429980610a62ac842990b2303a211c4e10dbd106e612841b9136106e44e8476881f0244207c351081f18cc09343cf86ba0f3e13a83cf8a6204321b6c35106d90f1e0e883c783820cf213fc34504fd0e462de838985fe088a1c0c2f90b790dbe2de836f85e20eca09fc345027f0fa409fc07b027f019c09fc5bd027f074409fc1c1027f0ecc09fc703027f03c409fc39f027f080c09fc13f0a190d562708355872e0a9215ec4b9057b172c5e6427f812609fe13f82bd8fbe09d215cc29d0d210aa615282a983460aa627082a982fe17ea139c8cb04e7235c139c0cb04e70734139c2b905b5015e483805780ce015e2de805780ae0482048c091184502c65e780b1897202c6058827382ba09ce12b832c81632f3c058c4b901631e84058c257016309cc058c81501630cc4058c605012f0b444694091812e02463e58091812202c63ec80b1981202c62b48532812f02c404bc0970553303c154c8f905533074154c09105530234154c87d0553300c154c633055318ec154cc250553137c154c94305532de4154cb7b05531544154c8d5049322540bec897049102c604b80b1981e02c604880b190fa02c660180b1834602c63188c24812f024404bcb2d012f300c04bc097016302c40bec63302fb18ec3bc40b1812e02c6058817d812205f6046817d965a05f643e817d980605f61c2817d886e05f6152817d984a05f6315817d979205f626f817d921e056601888d4812f024404bc63f012f300c04bc0b1012f21f404bc3cf012f024404bc08d012f139404bc159012f307404bc345012f2cb404bc2a9012f0e2404bc467012f05f404bc039012f049404bc13f012f0af404bc331012f03cc04bc755012f094404bc259012f08d404bc257012f16ec04bc7a1012f025c1aac5bd06ab10ec409431989ba0c66214861c816302c418cc63f012102c660180b1965a02c604880b181620c664af831986320d56612835599460d563158355978a0d565be83558b7a0d562e38355892a0d563748c18863302c418cc95f06330c641aac5c706ab12541aac4fd1831085e47c8217842e0d5615686e2863302c418cc95f0633300c18ccb2d0633056418cc09106330c641aacb7d06ab16f41aac32306ab30641aac4e306ab18e45e44323920e0c8e033832380ae1fd218cc639178902c648380b182b202c660e80b1812202c604680b1868a02c659680b190fa02c660180b18d8602c60d080b189ea02c622280b181620c660a2831980d20c66227831998320c666048319824a0c66373831981e60c6607282a788821e820bec039065d05660488159811a0566065815982b205f610f817d981e05f210fc8f906dd05f60ac817d812205f6596817d980605f60be821f8c66087e31d821f851630920bec15902fb02440bec17d043f24ec10fc631184905f6601817d90fa05f6048817d811a05f6065817d854e05f6152817d82fa087e3188c2482fb05640bec09102fb2cb40becc0302fb05f410fc5f3051505f60ac817d920a05f6066817d843e05f2182c595098505f6275817d863205f6191817e82b305f40accc0f02b10b2e641832c807317a401c417d819605f662d817d983a05f6048817d811a05f6601817d91f205f63a1817d91aa05f65bc817d96f605f644a817d912e05f60be82cb8c660b2e1c88c248493120c1e3417d812205f6046817d91f205f63f6817d90fa05f6601817d834605f6233817d984a05f665185bc82b303240accc0902b3032c0acc0bf02b302440acc08d02b30d140accb2d02b321f40accc0302b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c03fcb2b00ff00e403fc49100ff066c03fcb7b00ff2df403fc5bd00ff071403fcc1900ff01ec03fc06700ff201c03fc1fb00ff01fc38141c59806071660e81c59836071626f81c58b7a071651181c59656071604681c5812207161a281c58c42071609a81c583a6071621082c6826b306c09acc09026b10ac09ac6b3026b062409ac6b1026b13b409ac135038b2a840e2c1c518510b1e0e9841a858b18fc1c2416d980605b660e816d88da05b6009816d89be05b6611816d96fa05b665185bc8027308c009c46d00270244009c34500272df4009cc03002705b4009c013058b024c162c2b9058b09c4162c18d058b09fc162c29f058b0e8c162c5bd058b07c4162cca3058b193c60742b9819a0ae625d87a0802705b4009c0310027308c009c115002711b4009c19b00270d14009cb7d0027300c009cc1b00272cac009c0390027004c15cc313057301ec15cc0670573328c15cc7030573048415ccc25057301fc15cc1fb05730a7c15cc3a30573068c15cc2a905730ba460741fb80ce07ee03d81fb8bc607ee60481fb811a07ee1a281fb8d2207ee46a81fb8aea07ee2fd81fb827e07ee4418354802711b4009c5690025071633d86ec8027300c009cc1d00272df4009c46d00270454009c16d0027306c009cb2b00270244009c3450027288c009c5e300273024009c50300273064009c621002705e4009c1c5002700c4009c08d00272dec009cb79002716f4009c5950027004c0fdc94303f707ec15cc2490573120c15cc2090573126415cc243057312bc20d4249912a09263e488d48027300c009cc1d00272df4009c46d0027308c009c115002705b4009cc1b00272cac009c0910027066c009c345002700e4009ca230027178c009cc0900273064009c621002710ac009c6b3002705e4009c1c500271744009c74100271b84009cfb300273f7c009ce95002708dc009c01b002700c4009cee700273bdc009c14100271784009cdeb0027180c009c7a900271e5c009cdb700270234009cf29002742c4009cb7b0027303c009cf01002707d4009c0ad0027156c009c65700270094009ce550027083c009c66300273a2c009c02d00274144009c415002739bc009cef300273a1c009c65300271f14009c66100273bbc009c25500271924009c65f0027094c009c78100270924009c883002721cc009c97500273994009c01305733d7c15cc215057311a415ccfa70573013c15cc2cd05733ef415ccfa30573136415ccfd905733ee415cc56f0573119415ccfd505730c3415cc035057316a415cc687057319d415cd05705730d6415cd0550573117415cc25b057316b415cc63921810926601824986aa092623d841a838b18c46114179984605e63188c2482db0d140b6cc2302db124c0b6c48d02db05b40bcc09304e105b60cd816d868a05b660e816d984605b6237816d88da05b6601816d8b8e05b624a816d983205b6513816d8d5e05b6246816d828a05b6243816d800a05b6064816d981205b6088816d820205b62da816d806205b63d4816d8f2e05b6046816d96f605b660d816d965605b64c4816d807205b6310816d885605b6281816d89aa05b6359816d82da05e62f98179815605e63bd817983fa05e6162817988b605e65d78179858e05e65ee81798eda05e60e2817997aa05e615c8179983205e6513817991aa05e609981798aea05e644b81798b4a05e6183817990e60d5208ac46d022b024408acc23022b2dec08acb79022b2df408acc1d022b300c08ac7a7022b124408ac179022b0454124c5bd04931654124cca304933094124c27f0493156c124cc0f0493250c124c3d1049309242c5427f868a09fe049827f8f1a09fa08ac345022b11bc08ac1150eb505e66018179983a05e63d38179892205e62368179811a05e60cd8179868a05e6611817996f605e65be8179983605e65958179807205e626f817988ee05e6441817990e605e644581798a6605e6604817989c605e6612817982f20e5e60c839787d20e5e03383978b7a0e5e1d983978a160e5e0788397981e0e5e23d8397872e0eda285c55b0a170dbc23d4179983605e653b817990ba05e63428179885605e65478179954205e654e81798e9a05e6359817982f230a2271cc2309c7328c2de447788ee307226fc5c7106112be44b842888f7074423dc729085111de31f81e484ff1a6413f446d984611b62368477892a057a236c09108db0d140c840d1812603461a280d181a209fa20dc2750837148c28542718ec609c62758271817e06120e2cb2b038b288c0e2c25f038b2f6c357419b9806066e611819b833607160d081c5838a09c61d2827189b609c63188c24838b300c0e2cc23038b066c0e2c4a3038b1e9422f419b9846066e5bd819b96f2066e5be819b983a066e601819b84e2066e0cd81c5984a071649d81c5971a071620d81c5838a11b624a846d8a8211b6222846d8bc611b62de846d819e11b6604846d8a6e11b646a846d8f92120a0e2cc03038b30740e2cb79038b2dec0e2c19b038b30940e2c93b038b2e340e2c41b038b308c0e2c271038b02440e2c1c508db171c236c5e308db3024236c46d08ef124423bc6c508ef0d4423bc12708ef023423bc63b08ef10a423bc61b051511b62e3846d984a11b6018846d955a11b6201846d836e11b6280846d8b2a11b65a3846d9016) (ReplayFast.packedGroup 6 0x10240a2cb1b028b0af43fd403d980600f601b803d834200f60cf803d894600f61ca803d8ffe00f626d803d807a05166078145984a051608284f2818f300c063c037018f0e84063c091018f0684063c19f018f2024063cc1d018f0fa4063cc19018f289c063c635018f086c063c117018f088c063c2b3018f031c3f3407f980601fe01b807f834201fe0cf807f901201fe1d0807f802601fe60e807f812201fe465807f83a601fe1f4807f983201fe31a807f868a01fe10d807f822e01fe111807f818e129a01ec7a50d2d00de6118037806e00f6048803d980600f6248803d80fe00f61ab803d839a00f6065803d828a00f601e819187d20fca0a2cc03028b01fc0a2c037028b12440a2c535028b1f3c0a2c1cd028b0d5c0a2c013028b0b6c0a2cbc5028b18ec0a2c62b028b0aac362407f980601fe01b807f892201fe009807f868a01fe03f8145811a0516465814583a6051630d8145828a064631d8bc4828b004c0a2c07f028b02440a2cc03028b00dc0a2c491028b0d140a2c08d028b232c0a2c1d3028b186c0a2cc1d028b20240a2c3e9028b30640a2c635028b09d40a2c5f1178901fe1a2807f812201fe601807f806e01fe248807f802601fe093807f807a01fe37c807f87d2064201ec883007b202401ec423130500de6118037833600de60e80378f4e00de0098037980600de10c8037806e00f614f803d82fa00f660c803d807a01fe0e6807f819601fe29a807f8c6a01fe0e28bc4807b004c01ecc1d007b1e9c01ec219007b00dc01ec29f007b05f401ecc19007b024401ec345007b066c01ec08d007b300c01ec8cb007b074c01ec61b007b18d401ec275007b17c45e24037983a00de3d38037868a00de0cd8037848a00de0e68037819600de2228037983200de5138037806e00f62f7803d838a00f616d803d863a188201bc07f006f0d1401bcc1d006f1e9c01bc245006f032c01bc445006f306401bc513006f04dc01bc145006f049401bc03d006f13d401bc063006f185c01bc757006f073401bcc03006f066c01bc355006f004c01bc5a1006f2f2c01bcbc5006f306c01bc4b9006f14d401bc2c9006f187c01bc31d006f024c01bc2b9006f1d8c01bc2a9006f0a3c01bc2db006f00dc139c62504e73094139cc2704e7160c139c61d04e715541cf4245980609160cd824586aa091660e82458f4e091603f8245868a09160468245802609164688245919609162ba8245848a09ce066827384e60b1631d82c58bd20b1631582c585523092139cc1d04e7004c139c7a704e701fc139c19b04e7300c139c35504e70234139c8d104e7232c139c24504e70d14139c4bd178909160e98245983a09161a28245888a091660c8245848a09ce2f48273838a09ce40a8273848e18d2122c345048b074c122cc03048b2f14122c5690c35086660e82198f4e08661228219981208661a282198336086604682198026086660182198fa20866465821984e608660e68219819608663e782198c36086610c84f4848b178c122c0c9028901fe03f8c22838b0d740e2c5f302f501fe0cd807f983a01fe3d3807f802601fe048807f980601fe122807f981201fe162807f838a01fe14f807f82fa01fe60c807f80fe0b1e1ab82c7839a0b1e29a82c78c6a0b1e1638bc480ff306403fc08d00ff06bc03fc8d100ff232c03fc89d00ff074c03fc07f061b18d4186c35d058f17c413a41c5838a066a162c08d058b06bc162c7d1058b20ac162c8cb058b07ec162c0cb058b3284162c44500fd09160cd8245839e091602c8245848a0b162b4821a848b220c0e241fb919607ee1ab8272838b18fc0e2c63108b1066e60e819b8f4e066e048819b824e0d1203fc28d00ff306403fca2700ff030c03fc11500ff04d403fc20900ff01fc0cdcaf50a0905f6222817d85ae0fa209ac71907dd0456122849c80ff2f2c03fc1e300ff2e5434040138122004e601801396fa004e6118013802601fe0d0807f874201fe03f8115822a04d61d281358d8a04d613f8135826a05f62ad817d981e05f64a1817d8c62309209acc23026b004c09ac1a1026b171c09ac495026b13f460c411582be04566018115802604561d081158122045603f8115822a04d613f8135822e04d622f813581e20eca08ac8830d1901fe601807f802601fe1ca807f874201fe0d0807f833601fe1a2807f96f601fe5be807f983a01fe60d807f965601fe03f8115822a04d60468135874a04d601c8135901204d61c2813590e604d644581358a6604d609a817d983205f6033817d87d205f62de817d876605f6078847a826b307409acc1b026b288c09acb2b026b300c09ac809026b023409ac091026b0d1409ac621026b05e409ac4cb026b04d40becc0f02fb074c0bec62f058d04566018115983a04560098115983604560af807f834201fe2e3883080270244009cc2300272dec009cb7900272df4009cc1d0027300c009c46d00270234009c1150027004c03fc49100ff01fc0bec27f02fb05b40bec5e302fb156c0bec5bd02fb30240becc0f02fb328c0bec0f102fb30940bec94302fb20f40bec22302fb07340bec42902fb09240be416d812605b61a2816d892605b6246827080ff300c03fcc1d00ff308c03fc46d00ff004c03fcc1b00ff05b403fcc2500ff0b1403fc88b00ff21cc03fc88300ff045403fc4df00ff)) (q (ReplayFast.packedGroup 6 0xf460c40098026002603e800998e2002660e800980ca002660c80098122002660e80098026002603e800998e200260d0800983a2002647c8009981e00266118009868a002600480358b4200d660d8035818600d63c680358b3a00d6079803589d20c0a004c013001325bc004cf5f001323e4004cf0100130244004ce9500132414004ce650013303c004c1f500130a1c004c59700133b9c004cef70013195c004c907001336dc004c0ad00130bdc004cc1d001337ac004c60300133954004ce6d00133a34004c41500133bcc004c65300130d2c004c433001301f4004c1cf00133024004c23700133a1c004c7c500133bbc004c64900130d1c004c86100131e04004cc7100130194004cfb3001300dc004cf290013197c004c04f00133ea4004cfbd00133f64004c1410013083c004c02d001311a4004c2cd00131364004c56f00130bf4004cfd500130dc4004c1a100130d14004c009006b289c01ad0c1006b42c401acc23006b300c01acb7d006b2dec01ac1f1006b030c01acc1b006b3f7c01ad051006b2cac01ac77b006b00d407ac21501eb140c07ac1ab01eb03d408ac6e1022b1d0408ac76d022b1a1c08ac401022b415c08ac24b022b16a408ac675022b0d6408ad055022b117408ac25b022b16b408ac6310ba103d604880f5802603d648380f5834203d660e80f580fa03d663880f580ca03d61a280f582f20022032c1a100cb23e4032cc0f00cb308c032c90500cb241c032c49500cb019c032c03d00cb075c032c3b300cb2df4032c1ed00cb1684032cc1b00cb019407ac4b501eb14740b6403781ea00de0468037802600de47c8037981e00de60e803780fa00de0e78037981200de0d0803783a600de6118037806e04565be8115828a04560f88115971a04563bd81159836030e1a28108806f030c01bcc03006f0a3401bc4d7006f045401b4145984a05163188c2281eb004c07ac09101eb241c07ac1a101eb049c1a2407d81ea01f6009807d984601f6482807d980601f603e8145828a06461f48191892a064602b8191853e064614c8191994206460c886c2828b02440a2c07d028b004c0a2c8f9028b303c0a2c905028b30740a2cc19028b0a740a2419189c206461ae81918026064647c8191981e06466118191894e06462dc81918b3206462ce81918f4a06462f681918af206461cf819189660cb20a2c62f028b088c0a2c635079d01f6009807d91f201f6607807d984601f6482807d920e01f660e807d828a01f61f4807d892a01f6033807d853601f6147807d876601f602b807d96fa01f62d0807d983601f6049807d8a3a01f60c8807d896a01f625d807d83ae01f634d807d98b6048a02bc90500af241c02bc06700af0ecc02bcc2300af125402bc8f900af303c02bc07d00ad06466118191892a06460b6819198b606460cc819180e21fd20b6c06702db01ec0b6c72b0241051607a81458026051647c8145981e05164828145983a05160488145828a05b62d0816d983605b6049816d868a05b614e810c828b30640a2c345028b13f40a2c5c7028b057c0a2c29d028b30740a2c091028b18d40a2c56504e903d61a280f5834203d604880f5802603d648380f5824e03d661180f58c7203d61a280f581ea05160d08145812205160098145983a051647c8145981e051648281458b42051660d8145812605160868145812605160098145920e051647c8145981e0516611814582da051608481458b3a05160798145824205161088302821b07a413a40f5802603d65be80f5807a03d614e80f482130ae413840f5983a03d660c80f5802603d648280f5812203d647c80f5981e03d631780f5844603d631a80f5821a03d6291827481e301cc2cd40c58732031607a80c5826a031605f80c581ca031660480c580b204a201ec1a1007b308c01ec49500ad00de33e8037983200de513803795ea00de2828037837200de0de80378c621212009cc2300270244009c03d00270d5c009cc03002700dc009c3a100270684009c013018b3074062c19f018b2024062c1cd018b14d4062c3e9018b3064062c635018b09d4062c0f1018b0314084c5f1178903160e680c5892e03162c180c58fce0316062822281e300f4078cc0301e300dc078c1a101e3067c078c80901e30734078c3a101e30fa4078c4fd1831031e5ed8c2480ff225c607403d984600f6601803d806e00f61d0803d834200f6009803d983a00f6048803d807a01fe046807f874a01fe465807f901201fe0e9807f87d201fe60c807f8c6a01fe1a2807f8c3601fe13a807f8be22f1201ecc03007b00dc01ec395007b0e8401ec1a1007b004c01ecc1d007b024401ec19f007b316c01ec4a3007b202401ec07f007b005401ec345007b14cc01ecc09007b32bc01ec719007b1c1401ec8d3007b031c01ec1d1007b070401ec03d01e315d4078c10901e3171c078c14501e33064078c06701e31fd4078c21d01e30644078c0f103370bec0cdc3c70337303c0cdc4cb184906462e384a6828b171c0a2c3ed028b30940a2c33d028b163c25341098aea042640481098a66042660481099062042660d8109812604263c6810984fe04261d48109848604262658109912a042661281098b1e04260a281099832042624a810980ce042610e810982120d8a0a2cc25028b289c0a2c0c3028b0ef40a2c209028b) (ReplayFast.packedGroup 6 0x42e295810b88623062069c7a508bd02ce2b580b38ada02ce069810a80ff002403fcc1d00ff301403fc7a700ff05b403fc52700ff005403fcc2300ff120403fc36b0bc9018660e80618f4e018600a8061980a018600480619846018641a8061979601860f1806187ca01863808061897201863c78061879201862e7806194e201863978061816601861ab806180c201fe253807f83c201fe362807f8f4a01fe0c7807f80fe235a0c7c357031f063c0cdc2d1033716140cdc5830c85038e0c880e39832038e1a280e3802a038e1ec80e38992038e35880e384be038e1e480e393e6038e1f280e393e2038e2b880e38336038e04580e3877e038e29680e381c607220cdc511181106461a28191812206460f08191971206461f2825e831f171c2dc41798b3205e63218179873e0b2a0b6c52702db0d740b6c35302db08840f0405b82d6016e08f805b80b605b603486ec82c30d34423414d8b1e05362c8814d86ae0536168814d8b0a05362c1814d89d605361cf814d865605363048332827b3d7c09e41458032051679481458cb605160a081458bc205161078145861e051618d81458b2e051677b81458cae051633181458016051621981458d2a051613481459cda05167468145882a051677981458ca60516330814590c205163c083f8827b006c09ecef7027b195c09ec663027b0c6c09ece8b027b105409ecef3027b194c09ec661027b095409ec019027b196c09ec00b027b218409ecfad027b19c409ec269027b39b409ece87027b1f1409eceef027b192409ec65f027b013c09ecfa9027b053409ecfc3027b035c09ec7ad027b15bc09ec73d031d049e1a2841a82331fc4090411583a604563ec81158bea086a07ac33101eb093411140d9853a036629980d9981203661a280d983a6036634880d98c4603662d580d980c602de14e80b783de02de00880b78a4615ca048c34501231f0c048c7d1012102d62c980b586f60c1a059c34501670054059c8cb01672344059c16101670e3c048c7d301230784048cc0901230824048c5230123022c048c243039101f61a2807d85fe01f6176807d844601f60e8864c80cb06c4353403d88ce0e2201bcc25006f241401bc4e1006f243c01bc39b006f234c01bc54d006f157c01bc1d3006f1f4401bc2af04f5004e44d877e8013004c004c009006f032c01bc1cd006f23e401bcc0f006f308c01bc037007b15f419f4037802600de4828037812200de0048037839a00de4838037819600de460803786ae00de47c8037981e00de6118037983a00de60180378b4200de60d8037812600de19f8037855a00de0478037885e00de2c1803789d200de1c98037821a00de01e8037853200de09380378d8600de10b8036807b067c01ecc0f007b0e4c01ec3b3007b1b0c01ec103007b13841854037802600de4828037812200de611803791f200de6078037801200de0e68037983600de049803786ae00de0868037853200de14d8037872600de6018037984a00de2c98037806e00f62de803d85a200f62c2803d8b0600f601e8065834201960cc80658d86019627080658c96019614a80658b46019628e806589d2019613b80658baa019608c80658472019626284dc807b004c01ecc23007b002401ec5bd007b161401ec8f9007b303c01ec093007b0d5c01ec907007b032c01ec755007b12d40bd4037802600de6118037984a00de47c8037981e00de2c98037853200de14d8037983600de0498037801200de0e68037819600de1ab8037980600de2db8037892600de246803785b600de1588037888200de0ff803782f600de26a8037816a00de0cc8037806e00f6059803d816e00f609e803d8a3a00f616e8318806f068401bc117006f041401bc225006f11c43614009802600266118009920e00260488009801200de1ae8037806e00f660c803d892a00f602b803d994200f6368803d824e00f662d8322806f024401bc009006f0d7401bc013006f241401bc07d006f074401bcc71006f23e401bcc0f006f308c01bcc1d006f00dc01ec065007b17c401ec5ef007b00f413c40658122019660e8065806e01961ae806580260196638806591f201966078065984601964838065824e01962d380658342019660e8065806e01961ae80659846019660180658b8e01962378065893e135201ec235007b0e7c01ec57f007b13a401ec599007b156c01ec107060500d60e0803583a200d618b8035864200d611a83a88013004c004c90500130244004c07d001331c4004c8f90013303c004cc1d0013002401acc19006b019c01ac057006b0ecc01acb7d006b07cc01ac5a1006b306c13f402189e600862538021984a00862ca80d880130244004cc1d001300dc004c01300132414004c07d001331c4004c8f90013303c004cc230013300c004c34500130024010c5a10043306c010c27f00431e34010c1f300431664010c57f00430c0c010c0630043040c010c0ff0043041c010c0e5004303cc010c5bd00431104010cbc50043061c010c3e500410026009800991f200260488009981e002603e800983a200261a28009983a002601b8009801200d60e0803598e200d65be8035806a00f62ad8054806f289c01bc09309f100d62e384fc8013004c004cc1d0013002401ac093006b306c01acb2b006b288c01ac5a1006b188401acb7d006b))) (q (q (ReplayFast.packedGroup 6 0x58c0d5c08b0357024c0d5c14f035730240d5cc1b03571f440d5c18f035706ac0d8c6f70363129c0d8c59303631c8c0d8cc2503630f240d8c41f036317340d8c18903631ac40d8c333036318a40d8cbdb036309340d8c4ff067d06ae60281ab831e06ae3d284a6831f171c0c7c4950bb905be01b816f92c605be607816f800a05be60e816f980a05be004816f868a05be0b3816f80fe05be0c7816f8b2605be2cc816f984a05be20d816f82de06ae60481ab980a06ae0d586c080ab106c02ac1c700a9063e004818f983a063e602818f82ce129a04bc4ab012f025c18341678b8e059e24a816782ce306207ec00901fb307407ecc0501fb00dc07ec96301fb001407ec07f01fb303c07ec0fd031f063c0d8c08b036330240d8c4a70363164c0d8cc25036316e40d5c80303570f240d5c6b1035706240d5c5cd03572f6c0d5c4ff0c51066e604819b8e0a066e46b819b82ae19b20c7c009031f30740c7c037031f258c0c7c005031f063c0cdc09b03370d140cdc0610337303c0cdc0fd033704940cdc11f033713840cdc4a703370ba40cdc6b501e1063e01b818f92c6063e07e818f8f4a129a07ecc1d01fb301407ec00901fb171c07ec49501fb306407ec43501fb03f460d4037981e00de0028037813600de0308037983a00de6028037801200de3468037806e063e1a2818f8eae063e099818f823e063e092818f81e20606607818180c2060660e8181980a06063468181800a060604d8181868a06060998181824a0606076818181d206063ab81818302063e60c84448303022c0c0cc0903031f440c0c0870303024c0c0c345030313840c0cc1d030330140c0c009030302440c0c667030304d40c0c70503030f940c0c701030315cc0c0c0730303309c0c0c229030315340c0c06d0303154c0c0cc250303107c0c0c3d903030cc40c0c407052903c607980f18eea03c641a80f187ca03c613c80f1845203c62b580f1805e03c607885728267171c099c4950267031c099cc1902670254099c08b0267024c099c09102673024099cc1b02671c640994037800a00de01b809b819e026e06585ea806f24ec01bc7a5006f303c01bcc1d006f301401bc68d006f138401bc005006f018401bc009006f05dc01bc5c5006f047c01bc125006f200c01bc02f006f00dc04dc08b0137312c04dcc0901370ec404dc67701371f4404dc69b0137161404dc57b01370eac5e5403781d200de6028037900600de49d8037984a00de3d2803789c200de0d280378d3600de2c280378af600de04d803787fa00de2a58037979600de25c803682ef24dc0bbc93902ef30740bbcc0502ef1a340bbc06102ef171c0bbc49502ef30640bbc177030302540c0c08b0303312c0c0c093030305b40c0cc09030306040c7cc1b031f1f440c7c989031f01740c7c7a9031f1a940c7ca1b031f111c2d94177892605de49d81778f4a05de60e8177980a05de3468177981e05de2708177834a05de34d8177825205de2268212800b001414e404d972601365ca804c800b00140bbc5c702bd05be0ef81c8800b00140b7cb7d02df30740b7cc0502df00240b7c6b902df30640b7c43502df03f460d4167886a059e07e8c1a8217149c3c740fd8a561e3a002cb79000b2df4002cc1d000b3014002c1a1000b042c002c975000b259c002c5df000b1ae4002c351000b117c002c4ef000b3064002c595000b001407ec0cf01fb22cc07ec7db01fb031c07ec16d01f9001622f80058b2a00165be80058d72001660c8005813e00161a880058bbe00165bd800596f2001604880058fb6001619c800588de001606380058212001626a8005819200162438005983600166048005800a059e25b81678d4a059e3e881678d12059e1ed81678dda059e0b3838282db024c0b6cc1b02db2c7c333410b821605b6067816d983a05b60d0816d96f605b65be816d980a05b61a2816d82be05b631b816d88de05b6063816d983205b63ad816d812a05b6045816d983605b660481338d4a04ce50d813380ba04ce38284d0821700c4085cc1d02171ea4085c79702170684085cb7d02173014085c15f0217027c085c63702173064085c0910217042c099c8d502670534099c2a5026721bc099c34502670424099c0c70267306c099c0c902671a94099ca1b02673024099c68902672624099c6a7026714e4099c13302db05bc36b41618b2a058644e81619126058615184c2829b124c0a6c1a1029b13840a6c0d3029b0d140a6c46f029b031c0a6c575029b17ec0a6c4d5029b02bc243410b8342042e3e8810b9812042e06480c7868a05da048c08b012316243eb4061983a01860308091853e024615081e480c33074030c7a700c30054030cc0500c3063c030c16100c3063c030c00900c33074030c10b00c3171c030c7a700c33014030c06101231b04048c4a10123200c048c3c901231ac4048c4a301233074048c7a701230054048cc0501231e94048c07f0123232c048c4ff01230534063407f82da01fe0f1809080c301fc030418f8216063e2e3815e82173074085c10b031f0a7c0c7c2a103c905862098161899a058636c81608217042c0c7cc1d031f30140c7c009031f17940c7c3e5031f149c41a405583ba0152085cc1d0217042c0c7c29f031f0a840f2410b983a042e3d3810b980a042e004810b82be042e2f2810b892a) (ReplayFast.packedGroup 6 0x14e604805381f6014e2b9805380e6014e1e48053810e014e04080538e3e014e465805380a604de38c81378fde04de0d68137893204de2a68137830204de2cd813781d604de35e81378b2a129a07dcc1b01f7025407dc39d01f726542e440538126014e60d80538132014e10480538a12014e0fe8bce809b306c026c3ff009b224c026c82b009b235c026c05d009b1c64026c0b1009b1454026c27d009b01ac026c59b009b014c026cc19009b08ac026c321009b013407dc4ff05b5014e4498053892a014e08f805380a603ee07580fb837e03ee1d680fb8b1603ee3f180fb8b2a03ee04c80fb907e1712017cc1d005f3014017c037005f128c017c005005f026c017c061005f00bc07dc18301f70cec07dc18501f711bc07dc6c101f703ec2dd402f983a00be602802f806e00be251802f800a00be04d802f80c200be004802f81fa00be1a2802f84f200be2b5802f845200be119802f8ae600be039802f826600be1b0802f823e00be092802f805e0a0a03fcc1d00ff301403fc03700ff01fc09bc29f026f0a84152407f80fe04de6078137983a04de6028137806e04de09b816390ea058e0c181639896058e277835e826f01fc09bc095026f303c09bcc1d026f301409bc037026f128c09bc005026f026c09bc061026f002409bc0fd026f022c09bcc4b026f024c09bc081026f021c09bc56b026f15cc09bcc09026f078409bc3c9026f01cc09bc05d026f066c09bc0b1026f166c09bc06f026f01ac09bc54d026f01b409bc553026f09f409bc13702c704cc0b1c0f102c712e40b1cbcb02c714dc0b1c5ed0b8903c619880f1902a03c209bc485026f165409bc297026f0a54078c2cf11a502c660d80b18e4a02c609280b1983202c62e380b18d4a02c609a84d080ff307403fcc0500ff00dc03fc07f01630a7c058c2a1054901fe607807f983a01fe602807f806e01fe03f80b190ea02c60c180b1816203c6277835e81633074058cc05016300dc058c07f01630d440c1407f801201fe60e807f800a01fe07e807f981e01fe602807f806e01fe251807f813601fe030807f868a01fe13c807f846601fe099807f823e01fe0788124806f001401bcc1d006f301401bc009006f138401bc03700ff24d403fc13700ff02c403fc1a100ff1b6403fc3a100ff058c03fc14f00ff059403fc07f02ef03f40bbc08b02ef30240bbc56b02ef0f240bbc1a702ef0cb40bbc4a502ef0cbc0bbc24d02ef234c0bbc8d702ef0b440bbc31f02ef1c140bbc7190a4902c60bb80b18f9602c609b80b1806e02c649a80b189c202c600280b1813602c660e80b1980a02c20e2c58308c502c61a280b1812602c660d80b1967202c20bbc13702ef00dc0bbc93502ef13840bbc00502ef026c0bbcc1d02ef30140bbc34502ef022c0bbcc0902ef1f440bbc15102ef05dc0e2c247038b069c0e2c815038b0cc40e2c8d3038b0b4436041a7897207120bbc00902ef30740bbc13702ef00140bbc0fd02ef01840bbcc0502ef05dc0d3c963034f02540d3c08b034f30240d3c7d1034f026c0d3c093034f01740d3c19b034f306c0d3c56b034f0f240d3c78f034f1ac40d3c445034f30640d3c989034f069c24e4177800a05de04d8177806e05de09b817782a205de0048177983a05de07e8177928605de612817780c205de04d8177823e05de0928177801e05de0458177981205de02e81778fa205de0498177983605de0408177868a05de04a81778ae605de0c081778a7605de2a1817781d205de0758177888a05de34c8177983205de1d7817782da05de1158177931205de1b3817787aa05de33481778e3e05de0b581778d6e05de2c1883a82a330740a8cc05026504de01b8137928604de612813789c204de0028137983a04de6028137801204de09b81518342054636c81518742054603f815181fa05461a2815184f2054613a8151845a05461fd81518bae054646981518376054646581518a1e05462b981518792054660481518872054638c815181ba05460bb815182a2072639781c9894a07162568bca82ef06840bbc4d502ef0c940bbc2850a4904de14e8137826e05de01b8177928605de6128177800a05de04d817780c205de60e8177980a05de0048177823e05de0928177801e05de3d08177868a05de0c2817786c205de09d817782ee06062b581818ae6060601787b082ef0f940bbc601178904de2378137800a04de04d8137868a061201bc037026f04dc0bbc26502ef00dc0bbc13702ef05dc0c0c875030105de09b8177983a05de6028177806e05de36c81778f9605de6078177800a05de04d817780c205de00481778f4a05de49d8177984a05de0bb81c5824a071607481c581da07162e281c5837a071660d81c58822071637281c5921e21920dec3a707bd05de01b817790ea05de0028177813605da0d8c0f3036303940d8c793036311043fb41ab8f4206ae24981ab891a06ae0b781ab887a06ae25a87f682df303c0b7c69b02df07fc0b7c4ab02df192c4694137983a04de6028137806e04de36c8137981e04de0028137813604de0308137868a04de06381378f4204de0c28137824a04de3c98137882204de09b816f81e61e6a01bc037053903f61f280fd8a4e20d201bc0fd006f00dc0b7c96302df303c0b7c4e102df00140b7c09b02df30740b7cc0502df00240b7c16f0357)) (q (ReplayFast.packedGroup 6 0x3c00bcc1d002f03f400bc4e1002f003c00bc009002f001400bcc1d002f301400bc56b002f15cc00bc073002f017c00bc935002f250c00bcc25002f1ebc00bc54d002f14ec00bc07f002f167c00bcc09002f031c00bc199002f067400bc0eb002f04dc00bc591002f181c00bc60f002f005c00fc341003f189c00fc2b7003f1b3c00fc011003f306400fc13b003f07ac00fc44109a9005e0ce80178332005e08a80178e86005e2b580178ae6005e0398017871a005e4698017802e007e44c801f984e007e09d801f894a007e194801f8692007e0b4801f8046007e11f801f803e02f620880bd884e02f625880bd983602f61e180bd81be02f60ff80bd843602f608180bc826f129c075c00901d73074075cc0501d7031c075c1a101d7173c2b540c780be031e4a180c7984a031e06380eb894e03ae2c880eb983a03ae60280eb801e03ae00480eb984a03ae3d780eb8ae603ae29d80eb80fe03ae3a180eb887a03ae20880eb8186306a063c009018f003c063c05f018f250c063cc25018f1ebc063c573018f14ec063c07f018f1d0c063407f8d32049a02fc00900bf001402fc56b00bf15cc02fc07300bf0f2402fc4e100bf003c02fcc1d00bf301402fcc0f00bf01bc02fcc0900bf01fc02fc11500bf04dc02fc0eb00bf054c02fc59d00bf164c02fcc2500bf107c02fc05f02c706840b1c19902c706740b1c48f02c713740b1c2fb02c704ec0b1c16502c730640b141658e8605961f481658fea05961c681658682070a0b1c13502c707ac0b1c3ed02c7000c0b1c1bb02c711040b1c34109a9017e3a1805f983a017e602805f8012017e0a6805f8362017e092805f8256017e2f2805f80ce017a0a9c00902a700140a9c11502a7303c0a9c56b02a715cc0a9c07302a7003c0a9cc1d02a730140a9c5c502a7025c0a9c1b102a703a40a9c14d02a706740a9c10302a708740a9c7dd02a713740a9c2e302a70f8c0a9c10f02a704ec194414d8e861e82075c11501d71d0c075cc0f01d73074075cc0501d7171c075c49501d71234075c46f01d73064075c13501d707ac075c0eb029b164c0a6cc25029b103c0a6c7a1029b13540a6c1a1029b0d040a6c3c5029b06ec1ec40eb983a03ae60280eb822a03ae3a180eb89c203ae075814d8356053620f814d820a0c1a09bc009026f001409bc07f026f003c09bc573026f01bc09bcc09026f138409bc7a5026f24ec09bc4a701d73094075c53b01d71534075c11501d71d0c075cc0f01d70524075cc1d01d73014075c49501d7124c075c48d01d73064075c16f01d707ac075c1a501d712d4075c08901d70684075c19901d7045c075c25d01d7063c075c21b01d7182c020407f981e01fe270807f801e01fe004807f868a01fe026807f84ea01fe017807f83a601fe0e6807f83e60ee2037c0050a6501ae004806b800a01ae60e806b8ae601ae602806b894601ae22f806b8b2a01ae5bd806b96f201ae36d806b80b201ae1ba806b80c201ae1eb806b843601ae612806b88fe01ae0ec806b893201ae20e815280c30024030cc1d00c3057c030c5c700c3117c030cc0500c30324030c6db00c30164030c2fb00c3179409440378db600de02c803787ea00de172803787c600de0878328801f003c01bc005006f002401bc15f006f125401bcc19006f307401bcb7d006f027c01bcc05006f14cc01bcc09006f07ac01b40538cde161a01bc167006f0684061400f800a003e004800f82be003e24a800f9832003e22f800f8b2a003e5bd800f96f2003e60e800f980a003e299800f9812003e0078037806e014e6078053868a014e02680538a4e014e2e180538a56014e60d80539436014e02980618d4a01864c48061822201860d480618916018610e80618e5a0f6a029cc1d00a73014029c4a3018d01362b9804d81c200ba01bc005006f002401bc45f006f166401bc345006f00bc01bc523006f145c01bc6990da500be13a802f84f200be1f18698801f0024007c005001f2df4007c09f001f057c007cc1d001f3014007c167001f0684007c14d001f031c007c0cf001f0444007c4290435001660e8005980a001601b8005800a003e14f800f85420a92002cc1d000b3014002c037000b003c002c183000b128c002c005005f00bc026cc4b009b0ec4026c09b009b0184026c009009b03f4026c08b009b024c026c081009b15ac026c573009b3024026c073009b01bc026c1eb009b3064026c4950f65003e002800f806e003e03f800f805e003e625800f812a003e60e800f980a003e251800f8136003e030800f8012003e07e800f8116003e049800f8102003e043800f8ad6003e2b9800f83c2003e604800f8792003e039800f809a003e0a8800f80ba003e08f800f824a003e0cd800f801e014e029806b81d601ae613806b80de01ae035813784fa04de0788137838e04de0ee841881d701fc075c00501d700dc075c02f01d7312c075c00901d73074075c0fd01d70204075c08701d715cc075c56b01d701cc075c09b01d7024c075cc0501d7128c075c06101d70254075c1e101d7022c075cc0901d70544075c12501d7047c075c05d01d7066c075c05301d704dc075c0fb01d703ac0b1c16302cb306422241638122058e0b68163916a1f5209bc59b026f0c0409bc06b026f171409bc2d904f9014e00780538126014e2b580538116) (ReplayFast.packedGroup 6 0x8e098812c803f005c00fc009003f003c00fc005003f15cc00fc15f003f125400fcc19003f307400fc007003f250c00fcc25003f167c00fcc09003f024c0f540178012005e002801782be005e60e8017980a005e24a80179832005e00780178ae6005e0038017981e005e00b801f8946007e030801f9812007e04981ea802f307400bc009002f001400bcc0f002f057c00bc495002f306400bc45f002f001c00bc4e1002f034c00bc46f002f00dc00bcc09002f024c0f5400f8012003e002800f96fa003e04f800f82be003e249800f8272003e2f0800f892a003e60c800fa0a2003e60e800f8b8e003e858800f88be003e5bd800f96f2003e003800f812a003e732800f980a003e849800f9d2a003e045800f8126003e043800f853a003e604800f9836003e7ef800f88fa003e2b5800f8ae6003e4c4800f886a003e352800f8c42003e039800f88a2003e070800f8bca003e366800f8342003e018800f9bd6003e5e1800f976e003e58f800f88a6003e6db800f9dce003e301800fa182003e135800f87ce003e007801781ce005e39e8017841e005e00b801f803e008e794802380fa008e11b80239dfe008e16180238c26008e1cc80238672008e09e80a8803f117c00fc29d003f15cc00fc0e1003f165400fcb7d003f027c00fcb7b003f2de400fc893003f007c011c2c30047130c011c7050079007e14e801f8ae6007e0708052802f2dec00bc009002f057c00bc493002f039c00bc031002f3b9c00bc29d002f125400bcfb3002f306400bd051002f42c400bc45f002f399400bcc1d002f034c00bc967002f250c00bc07d002f3d7c00bcc25002f02a400bc237002f3bfc00bc3990289003e018800f9dce003e732800f8bc2003e301800f8636003e2cb800f9dee003e00c800f88be003e070800f9812003e14e800f82be003e24a800f9f66003e60c800f96fa003e828800f813e003e858800f96f6003e5bc800f980a003e607800f9e02003e056800f8292003e0fa800f90b2003e32b800f841e003e15d800f9caa003e016800f984a003e2e8800f869e003e7cd800f9cda003e19a800f8e82003e3b6800f8b5a003e746800f85c2003e3e2800f8e0a003e779800f9dde003e329800f8c92003e1a5800f868e003e230800f8016003e12a800f84a6003e349800f8f02003e000800f801e005e2bb8017835a005e1dd847e801f00c4007cee7001f034c007c967001f2f8c007cf29001f3d7c007d08b001f08dc19b4007853a001a006c059001b0304006c4c70bc5001e60e8007801e001e07e8007983a001e6028007802e001e2518007801e001e0048007800a001e2b580078792001e00f8007805e001e08a80078046001e6128007800e00360ea800d981200360a6800d801a00fe239803f897e00fe09a803f979600fe5c5803f8eda00fe44b80a2801b3074006cc05001b306c006c1eb001b1044006cc19001b17f4006c4950d81001e0118007984a001e003800d80120036002800d801e003600b800d803e0036017800d822a00363a1800d8ad600361e4800d8ae6003660e800d980a0036251800d91a60036465800d8376003644c800d802a00360be800d98320036006803f829a00fe38c803f83d600fe25f803f8eda00fe0b9802a801b0054006cc09001b1b6c006c059001b178c006c0ef001b01b4006c21b001b04a4006c0a1001b11bc006c863001b10f4006c7a1001b0f8c006c10f001b1044006c329001b306c006c03f001b003422040238012008e0028023801e008e00b8023803e008e01780238e86008e2b580238ae6008e60e8023980a008e25180238b3e008e011805f8a9a017e039805f8682017e2b1805f80a2017e031805f830a017e1b0888880473074011cc050047128c011cc0900470534011c38d004705f4011cc19004707ac011c4bf004720d4011c0f90047215c1524007800a001e0078007802e001e00f8007805e001e08a8007983a001e449800787e2001e46b800783aa001e60480078e0a001e38c8007800e008e6128023860a008a003c009000f0014003c00f000f005c003c01f000f00bc003c115000f0fc4003c1d5000f3024003cc1d000f3014003c4a3000f224c003c8d7000f0054003c17d000f3064003c1eb000f1c64003c705000f15ac003c3c9000f15cc003c7af000f14ec003c627000f088c003c14d000f224c003c4bf000f2f2c003c851000f2e54003c00700bf127402fc20100bf1abc02fc19300bf065447b400783f2001e003872c805f0024017c573005f3074017cc05005f14cc017cc09005f0d14017c275005f00bc02fc1d300bf073402fc7af00bf152402fc8cb00bf06ec02fc7190931007e004801f800a007e2b5801f8792007e60e801f980a007e00b801f8946007e007801f981e007e00f805f8e86017e3f2805f8d8a017e3d3805f8f42017e0be805f8362017e60c805f8252017e092805f80b2017e2e3805f891a017e604805f826a017e0f5805f881e017e220805f984a017e15f80b480473074011cc0500472e34011c6e50047306c011c05f00471d0c011c4a30047008c0bd405f897e1d3a011c2d50b81007e607801f983a007e602801f802e007e251801f801e007e004801f868a007e026801f84ea007e13c801f805e007e0e9801f85ae007e0e6801f83e6007e0c2801f91a6007e18a8308802f)))) (q (q (q (ReplayFast.packedGroup 6 0x1e61280078c720642002cc1d000b003c002c0fd000b0a74002c005000f0044003c007003f307400fc06f003f302400ac093002b09bc00ac1eb0e2500460048011800a00462b58011879200462b98011801e00460038011983a004660280118116004604980119812004607d80118022005601180158946005600f8015805e00564228015802a00a601f8029812600a660d8029811600a66048029812a00a63108029826a00a658f8029805200de01b803d839a00f60e8803d838200f60dd8230806f302401bc135006f309401bc223006f1ef401bc3d7006f066c01bc47f093100a6612802983a600a63e480298bce00a6111802988fe00a63fe80298a3200a63c486be802b309400ac4a3002b024c00acc1b002b022c00acc09002b15ac00ac0fb002b020400acc4b002b15cc00ac073002b00a400ac095002b005401bc4a7006f0be401b402f803e00be002802f801200be003802f802200be60e802f811600be604802f8ad600be049802f81f600be60d802f989600be2b9802f80e600be014802f879200be3d7802f88d600be2a6802f8d3200be244802f8d9e00be111802f84fa00be028802f983200be023802f8c4200be58f802f8e5a00be273802f840a00be105802f870e114200fcc1d003f301400fc005003f002400fc007003f003c00fc011003f008c00fc4a3003f024c00fcc1b003f022c00fcc09003f15ac00fc0fb003f020400fcc4b003f15cc00fc073003f00a400fc3c9003f125400fc493003f123400fc6a5003f114400fcc19003f115400fc453003f188400fc135003f262400fc3d3003f081c00fcb1f003f0ad400fc01f005f3094017c3d9005f225c017c705005f10a4017c8d1005f16ac017c1c50da9007e2b9801f8f5e007e235801f8a9a007e00f802f8d3200be244802f844600be13e802f80a200be396802f808e0812011cc1d0047024c011cc1b0047022c011cc0900470024011c56b004703ec011c0810047312c011c573004701cc011c02900470f24011cc0500471384011c9350047069c011c94300473094011c7af004711ac011c54d00471a64011c489004702dc011c6cf0047088c011c051004704bc011cc1900470124011c32f00471884011c2e700472c7c011c72d00470814011c20b00470e1c2284011983a004600380118126004660d80118116004660480118012004600280118ad6004607d80118102004662580118ae600460398011805200460078011812a00466028011981e0046011801189460046017801180b200466128011802a00463ed80118d8a00463d3801180a6004601e8011824a00462cd80118a8e0042029cc0f00a732bc029c0d900a703a4029c37900a70494029c03700a7032c0294015984a005625180158126005660d80158116005660480158102005662580158e9e00565c68015979e005602f8015807a005603080158a3200562a4801588fe00560088015835e005600a812480c31654253405f984a017e0e9805f8f92017e1b9805f88fe017e2bc805f8a6e171202cc02f00b3139c607405389562342017cc1d005f3014017c023005f128c017cc0f005f001c017c093005f306c017c08b005f3024017c081005f0024017c005005f15cc017c56b005f01cc017c029005f0f24017c00f005f0254017c5c7005f1254017c493005f1234017c6a5005f3064017c135005f2624017c6cd005f007c017cc25005f2a8c017ca97005f0f64017c46f005f00bc029c62900a7066c029c1cd0f7900be348802f81b200be08382ee803f052400fc573003f15ac00fc073003f153400fc01f005f0dfc6134023800a008e0048023981e008e0a48023983a008e00380238126008e04580239812008e2b5802381f6008e04080239896008e2b9802380e6008e01480238792008e0078023980a008e011802f805e014e612805380a601660d08059833201662e6805983120166613805981b201662ab862880a724ec029c4e100a7303c029c00700a7024c029cc1b00a7022c029cc0900a70204029cc4b00a7003c029c09500a70024029c00500a73074029cc0500a700dc253403f983200fe1f4803f8df205f201bc0e1006f00dc01fc03d007f004401fc12b007f049401fc0151035004607480118b360046008803f8a7e1a6201ec0cf007b032c465403783a600de3e4803781b200de111803788fe00de0748037825e00de1728037865e00de0cb80379546101a017c4e1005f303c017c573005f15ac017c073005f1ebc017c593005f11ac017c54d005f1714017c699005f1b54017c59b005f025c017c583005f1c243394023800e008e6258023800a008e2708023983a008e04980239836008e04580239812008e04080238012008e2b580238052008e2b98023801e008e6028023892a008e2498023891a008e3528023831e008e60c80238342008e09a8023803e008e612802387b2008e551802397b6008e00180239796008e237802383fe008e25b80238226008e2fb80238222122200fc573003f15ac00fc073003f11ac00fc54d003f122400fcc27003f133c011400f800e003e60e800f82be003e24a800f9832003e007801f87ca005e0498738801f0a74007c00f002f057c00bc495002f306400bcc1d002f001c00bc017003f007c017c06b005f3024017c09303d5008e0288023820e008e0c08023832e) (ReplayFast.packedGroup 6 0x4e2958013802600e601b80398a6600e608a8039811200e6604803989ca00e6017803989c200e649d80398d6a00e601c803b807600f6346803d833200f6247803d90aa00f626e803d90be00f60f3803d8ae200f62a2803d8a7a00f60e8803d887600f61da803d8a5e036a01dc093018500e61a28039981e00e62da803988de00e61838039823600e6083857e806f024c01bcc1d006f301401bc6d90185004e0028013800e004e29580138126004e5be8013981e004e0f88013811a004e60e8013980a004e0098037806e00e62728039805e00e600f803989c200e62cc838a806f074c01bc62f024d004e0028013800e004e29580138126004e5be8013981e004e3188013984a004e31c80138046004e00980378b7a00de2cc801e80270014009c09300272df4009cc0f002707c4009c08d00273074009cc05002716d4009c4930027004c01bc345006f139401bc46f006f00bc01bc4e1006f0c1c01bc5fb006f041401bc101006f1a6c01bc0af030d00be049802f8946030a009c005002718c4009c63900272dec009cb7900273074009cc25002718fc009c08d00273014009c93b00272e34009c4db002700c4009c8d50027004c017c89d005f0f64017c501005f06dc017c209005f072c1454023983a0642003cb7d000f303c003c005000f18c4003cc25000f18e4003c08d000f3074003cc05000f306c003c007004714cc011cc090047008c017cb39005f07ac017c039005f0a2c017c44f005f3064017c21b005f1254017c3450a15008e6078023800a008e00380238a66008e60e80239836008e5bd80238c62008e61280238c72008e0468023980a008e0178023804600de1f280378a4600de28b8037864e00de2bf80378da600de034803780ce00de21480378dda00de60c803782ae056a011cc1d00470014011c639004718c4011cc250047003c011c53300472df4011c63f00470234011cc05004700dc011c5bd0047156c011c02300770d1401dc4e50077007c01dc0950077206c01dc21d007715fc01dc36f00770bec01dc11b0077053c01dc1550255008e5bd8023980a008a01bcb7b006f2de401bc495006f1a9401bc18f006f306401bc3d9006f00c401bc8d5006f228401bc157006f082401bc4d3006f090c01bc095003d00be74a802f983a00be004802f800a00be31c802f8c6200be612802f983600be007802f981e00be003802f8a6600be604802f83ea00be732802f8ba200be860802fa16200be2d6802f96f200be5be802f815a00be780802f8e8200be31f802f9ebe00be828802fa12600be0e9802f918e00be3e4802f8d2200be367802f9dce00be375802f983200be7d9802f8cfe00be50d802f931200be014802f8b8e00be53b802f8b7a00be6db802f8b2a00be0178037846e00de0a28dea805f3094017cc05005f136c017caad0c8100a660c802980d200a60328614801f2e24007cb1f04bd001e60e80079836001e002800796fa001e607800783e2001e3188007984a001e31f8007811a001e6028007800e003e3e5800f90ea003e36c800f886e003e59c800f8022003e1aa800f8072003e2de800f868a003e272800f8b32003e2fd800f8662003e066800f84b2003e128800f84ae003e1cf800f845e05ea003cc1d000f306c003cb7d000f303c003c005000f18c4003cc25000f18fc003c639000f0234003cc05000f001c007c3e5001f148c007c039001f0a2c007c345001f0644007c011001f1394007c5bd001f190c007c599001f0334007c39f001f0cc4007c4e1001f0e54007c2f5001f1b14007c7a70249001e60d8007800a001e5bd800796fa001e6078007983a001e31f8007811a001e6028007800e003e04a800f9896003e048800f83c2003e60c800f8022003e2de800f8b32003e0078029894600a636280298f4e00a6018802991aa00a60b0802989ca00a640d8029888a00a6090802982aa00a617d802985ea00a608d80298d32089a007cc0f001f0014007cb7d001f306c007c007001f312c007c1e1001f0044007c5bd001f1664007c08d001f3074007c631001f3094007cc05001f1384007c93b001f1394007c00f00531a34014c14f00531bdc014c11b00530ccc014c20300530934014c4f100531aec40c400f981e003e002800f811a003e003800f9896003e0f0800f8c62003e612800f9276003e272800f89c2003e5be800f9836003e008800f8b7a003e2cc800f8122003e60c800f8116003e04a800f8c72003e017800f91aa003e007802983ae00a60148037903600de23a803785f600de1268226805f0244017cc19005f022c017cc09005f312c017c0cb005f0b6c017c05d005f0934017c1dd005f1aec017c333005f010c017c15d007500a662580298c2200a609280298d7600a60aa80298dee00a608d8029866600a61018029849a10ea003cc1b000f2df4003cc0f000f001c014c0110053156c00f40239276008e0b0802382b2136a00fc07f003f0d143c5401196f6004600280118c6200466128011811a004660e8011980a00460c7801183420046018801191aa004660e8011980a004624a80118d4a004660c801187b200460ab801182a2004606480119812004634486ec801f3024007c683001f147c007cb7b001f3074007c3d9001f2df4007cc05001f0024007c7a7001f07dc0714007983a001e00280078c62)) (q (ReplayFast.packedGroup 6 0x3094009c0070027250c009c4a300270edc009c1a3002718e4009c08d0027026c009c87500270644009c3450027235c009c8cb00272254009c835002704cc009c11f0027004c00dcc1b0037207c00dc02f00370b6434540138132004e121801380aa004e04a881a80233074008cc0500230014008c63100233094008c0070023250c008c4a3002318fc008c4cb00230edc008c1a3002318e4008c08d00232df4008cb7b002300c4008c011002714cc009cc090027004c00dc1150037215c00dc21f0037235400dc3270037226400dc8970037080400dc3d90037090400dc02f0037306c00dc1eb00371a9400dc13f1831004e60e8013800a004e3188013800e004e6028013984a004e5be80139286004e74a80138026006e017801b81a2006e246818c80273074009cc0500270024009c005002718c4009cc25002718fc009c0070027132c009c03100273b9c009c08d002718e4009cb7900272dec009c011002714cc009cc0900270924009c23700273994009c943002737ac009c14100271784009c60300270c6c009c09d00273bdc009ce8b00271054009cef300271964009d09300271744009d0c1002742c4009c5ad00271bac009c67f00272df4009c7a900271e5c009c3b7002736dc009c4a300271d04009cf5f00274144009cc1b00273f7c009c00f00271cf4009c20900273954009cb7f002739b4009ce8700271f14009ceef00271954009c34b002710cc009c0130037087c00dc8d500373ca400dc8990037225c00dc49900370f6400dcb5500371a9400dc0a7003704fc00dc11d1dfd004e5be801383a6004e45880138d22004e36780138446004e60c80138982004e50d80139312004e1c880138b8e00a2008cc1d00233014008c005002318c4008cc25002318fc008c0070023132c008c03100232dec008cb790023250c008c1a3002318e4008c08d0023141c008c87500230044009cc1b0027008c009c8d50027225c009c02f00270f64009c24100270804009c32700272e2c009c567062100460048011a126004600280118c6200462e880118c7200468608011a16200462d68011984a00465bc8011800e00460468011983a004660280118c7e004626580118062004628380118dd6004633f80118346004643a80119d2a00462a780119dce004600c801196f600465be8011928600466f58011876e00466db8011894600463a080119ebe00468288011801e0046104801196fe00460a08011846e00461a28011832200462f08011803600460088013843e004e46a80138c06004e77b80139e52004e44c8013912e004e01280139caa004e33280138932004e1ec80139d16004e32e80138372004e2018013882a004e7ce80138972004e5c580139de6004e1be801382b6004e10080138cb2004e10780139832004e7da80138482004e3318013805a004e34980138866004e73780139f56004e74380139f82004e3e280138002004e77780138caa004e330801390c2004e7d380139f7a004e7ec80138782004e7dc80139f46004e02780138cbe004e32480139dfe004e1c0801380f617ea003c005000f0234003cc1d000f303c003c007002703f4009c013006f306c01bc093006f00dc01dc039007700ec01ec115007b232c01ec1fb007b0d5c01ec583007b0a0401ec6d3046900ee003803b800a00ee046803b981e00ee01b803b807200ee317803b802600ee60d827e806f004c01bcc1b006f001c01bcc0f006f001401bc63f006f023401bcc1d006f301401bc03b006f0a4c01bc037007b1b6401ec413052100ee002803b800e00ee1a2803b802600ee60d803b812600ee004803b983a00ee07e803b981e00ee318803b984a00ee31f803b8c7200ee046803b980a00ee0c8803b903e00ee3f4803b810a00ee46b803b919600ee160803b83ba00ee114803b811e00ee1cf803b8d8a00ee2cc803b89c200ee254803b8f7600ee074803b81da00ee2b8803b887e00ee2248c2680273074009c0050027001c009c0fd0027303c009c63100273094009c63900270234009cc0500271044009cbcb00272e2c009c3450027004c01dc5330077302401dc0390077086c01dc6cf007718bc01dc275007701a401dcc1900770ebc01dc09500770fbc01dc9890077056c01dc3cd0077055c01dc8d10077032c01dc2ad0077160c371403983a600e60e688ca80270014009c009002718c4009cc25002718e4009c00700271edc009c34500273074009cc0500272f2c009c4b9002720d4009c411002703f4009cc0f002718fc009c08d0027026c009c1910027235c009c8cb00270b04009c0130073024401ccc190073125401cc03900770cfc01dc27d007716c401dc5850077160c01dc2d300770e7c01dc4a300771b1401dc24300771e9c01dc05b013100e660c8039810e00e60408039868a00e61268039838e00e6195803981e200e603b8039825e00e60a7803986ee00e61448c2680273074009c0050027001c009c0fd002718c4009cc25002718e4009c34500273014009c41100270234009c1910027232c009c1db00273024009c8d70027026c009c835002709d4009c05500270b64009c24300270264009c16b00271bb4009c05d00270684009c4a30027063c2164007981e001e0048007800a001e3188007984a001e0468007983a001e602800796fa001e0f88007800e) (ReplayFast.packedGroup 6 0x8e34a8023868a008e8608023a0a2008e3a08023917a008e45d802396f2008e8588023a126008e5c680238b86008e01280239836008e0118dea802f0a7400bcb7d002f308c00bcbc3002f18e400bc35d002f149c00bc017005301342e0401b800a006e47c801b9e02006e460801b9dce006e482801b9cca006e607801b83ea006e143801b9d2a006e2cb801b9dee006e32b801b96fa006e611801b80ae006e60c801b920e006e14e801b8a66006e008801b984a006e5bd801b9b6e006e056801b85ee006e60e801b980a006e860801b8282006e11b801b841e006e745801b861e006e20a801b9caa006e779801b9cda006e329801b9d0e006e1a5801b8f8a006e777801b8c92006e1a3801b84aa006e00d80298eca00a61ec8029880200a6130802988d200a62308029859a00a6129802989b200a63c08029805200be794802f849e00be7d4802f802600be1f2802f8a5600be28b802f802e00be60d802f80fe00be0c7855a80273074009c0050027241c009c905002723e4009cc0f0027308c009c00900270a74009cb7d0027015c009cc1900273ecc009c8c100273b9c009ce65002707d4009c28700273a54009c59700273bdc009c01900273c04009c65700270d3c009c23700273a2c009c41500273bcc009c65300270d2c009c00b002736dc009c0ad00270bdc009c1410027083c009c30f00273954009ce6d00273a1c009c7c500273bbc009c64900270d1c009c25500271a54009c01100271744009d0b1002716b4009c53300273024009d05100273094009c741002722f4009c8bb00273014009d0930027004c017cf5f005f15bc017c0d7005f02e4017c67f005f15fc017d08b005f4224017c069005f1524017c6e7003d00a6002802991f200a67808029918200a67738029920a00a67328029981e00a60fa8029850e00a674a80298b2e00a677b80298cae00a611b80299d1600a620a80299de600a63298029869600a648380299b6e00a6056802985ee00a60a08029841e00a618780299caa00a673680299d0e00a63e280299dde00a63248029868e00a612a802996fa00a66118029801200a602b8029983200a614e80298a6600a65bd8029802200a66128029983a00a66028029803600a63b2802987b200a6200802984c200a6230802984a600a63c080299f6600a600c8029869e00a600580298d2a00a61a28029a18200a682880298e8200a645e8029917600a65bc8029a16200a68498029971a00a62e18029802600a67af8029804a00a660d8029804637aa012c005004b2414012cc23004b23e4012cc0f004b0a74012c093004b0434012c0350fd1006e004801ba126006e60e801b980a006e002801b920e006e6db801b920a006e732801b91f2006e780801b981e006e056801b83ea006e5bd801b9182006e773801b9846006e008801b984a006e5be801b9d2a006e14e801b8a66006e02b801b9832006e2e8801ba162006e860801b8b5a006e0a0801b846e006e7d9801b850e006e2cb801b9dee006e00c801b8cae006e1a7801b9d16006e20a801b9de6006e329801b8696006e005801b85ee006e107801b861e006e72a801b9cda006e743801b8f8a006e777801b8c92006e1a3801b84aa006e34a801b8036009682880258e8200960f88025917a009645d802596f200964b780259ebe00966f58025800e00964308025983600963c08025804600961ec802582b6009635280259716050a011ce65004707d4011c28700473a2c011c41500473bcc011c653004702b4011c2f70047083c011c30f00473954011ce6d00473a1c011c7c500473bbc011c64900470d1c011c861004700b4011c4610047013c011cfa900471744011c5ad00473024011cc2500471004011c2630047035c011c0b9004719fc011c57f00471bac011c06909ed006e143801b8b2e006e77b801b8cae006e745801b882a006e779801b8ca6006e1a5801b85ee006e107801b861e006e72a801b9cda006e743801b8f8a006e777801b8c92006e1a3801b84aa006e828801b92c2006e4af801b9276006e7af801b8eca006e794801b90c2006e3c0801b850e006e745801b882a006e779801b8ca6006e17b801b841e006e187801b9caa006e736801b9d0e006e3e2801b9dde006e324801b868e006e430801b8cbe006e027801b9f52006e3a0801b97c6006e1ec801ba116006e20080f68027308c009c96f002718fc009c7c70027173c36040118c622162002cc23000b001414e40078126030a002c005000f18c4003cc25000f18fc003c639000f0234003cc1d000f3014003c0070023068c008c94300230edc008c4a300230044009c013003705f400dc0390037306400dc5330037086c00dcc09003701a400dc3ef0037006c011c345004700bc011c81f00470904011c11500472154011c19b0055006e009801b800a006e046801b8022006e01c801b8436006e034801b8a66006e604801b8446006e60e801b980a006e318801b984a006e003801b9286006e251801b8c7e006e1db801b82fa006e60c801b81fa006e31c801b9836006e0f5801b906a006e5e5801b801e006e598801b9436006e4c4801b9716006e396801b8ede006e1a2801b912e006e13a801b91ae006e04a801b8bce006e1e6801b96fe006e0a588f680273074009c00500270044009cc05002718fc009c6310027))) (q (q (ReplayFast.packedGroup 6 0x667af8019a11600660ff801990c2006633f80198f0200661fc801984ce006677380199f9200660558170802f03a40384015853a0056002801591f20056607801586f600560048015984600563188015920a0056273801588de00562c98015836a005660c8015891a005660e80158aba00560098015802200560a4801587fa005600a80178a9a005e29d80178a96005e2cf80178c32005e03180178222005e08380179812005e0cb801787ba005e1838017984e005e06e8017857e005e00b801983d600660de82a6802f0d1431140138012004e0028013920a004e47c80139846004e61280138c62004e607801389ce004e2ae80138026005e2fc80178af2005e14e80178c62005e60780178ae6005e29d80178872005e36980178082005e2748017808a005e083882c80270014009c905002723e4009cc0f0027308c009c00900273094009c6310027139c009cc1d00271574009c0110027004c00bc117002f0a7400ac631002b0ff400ac53b0fb9004e60e8013800a004e612801391f2004e60780138022004e61180138c62004e6028013802600562088015983600562738015891a001a009c00500272414009ce65002723e4009cc0f002707d4009c2870027241c009cdb7002702b4009c2f70027308c009c00900273094009c6310027139c009c48d0027164c009c01d002704e4009c20f00270c3c009ce55002739b4009ce8d00270bac009c68f002706d4009cfb300273064009d05100273074009c56100270044009cf01002742c4009ce95002703f4009c29d002711ac009c415002715cc009c56b00270524009c7af002715fc009c69900273be4009c54b0027018c009c11700270da4009c6d30027195c009cdeb00270db4009c0c500274304009c3cb00270d3c009c02d00273d7c009c5ad00273b9c009c33500271974009cef300271f14009c65300273bbc009c34b00271924009c43300270d1c009c46100271a54009c8610027013c009c78100273ea4009c00100273ef4009cfd900271e0c009cfb900273e8c009cf9b00270aec009c3eb002709fc009c45708a100460028011984600465be80118012004648280118022004e31c80138d82004e24a80139832004e60e80138b8e004e5e180138026005647c8015981e00560f88015980a005614e80158a6600563df8015821600566048015884a00560d0800680230024008c00500232414008cc23002323e4008cc0f0023004400ac5d1002b42c400ad0c1002b16b400ac013002b241c00acb7d002b414400acc1d002b309400ac741002b230400acee7002b006400ac1f1002b22f400ac8bb002b2dec00ace65002b07d400ac287002b36dc00ac0ad002b0bdc00acf01002b301400ad093002b0a7400ac057002b14cc00acc19002b3ecc00acc09002b07ac00ac015002f050400bc237002f0d1400bc20f002f027400bce8b002f0c3c00bcef7002f395400bc657002f042400bce6d002f0d3c00bcdeb002f068400bc19f002f316c00bce87002f00b400bcf5f002f0b8400bc469002f197400bcef3002f0b7c00bc653002f3bbc00bc34b002f192400bc433002f0d1c00bc695002f218400bc01700373ca400dc65f0037013c00dc0230037135400dc01b004b11bc012cfe1004b1b24012c81b004b102c10e40238882008e1b287648037308c00dc1f100370d1400dc1090037316c00dc52b00370a7400dc4d5003711bc00dc4eb0037156c00dc47900370f0c00dc3f700370e7c00dc1c10b5d005e0028017983a005e48280179846005e47c8017981e005e00880178026005e14e80178a66005e5be801780ae005e60c80179812005e00a801783e2005e0f58017984a005e1a280178212005e0cf80178342005e60280179276005e361801790ae0a2a009c00900270014009c9070027308c009c90500272df4009d05100273074009c8f90027303c009c01100273094009c74100271744009c8c100273b9c009c01900272dec009cb7900273994009c1f500270a1c009cdb7002702b4009c2f700273c04009d0b100273014009d09300273a54009c29d0027015c009c597002714cc009cc1900273ecc009cef70027195c009c34f0027005c009d0c10027006c009c5ad00270684009c19f00273d7c009c65d00270504009c2370027083c009ce8b00271d94009c30f00271054009c3d900273954009cef300271004009ce6d0027194c009c26100273a1c009c34b002711a4009c7c5002710cc009c2cd00273bbc009c69500271364009c52900270d0c009c3470027094c009c04f00271e04009cfa90027008c009cf29002715bc009c013004b035c012c5230f0d008e0028023920e008e0048023983a008e482802396fa008e611802380ae008e60c8023802e008e00d8023833e008e7af802391f2008e78080239182008e77380239cca008e607802383ea008e14380239d2a008e2cb80239dee008e32b8023846e008e7458023882a008e77980238ca6008e1a580238866008e6db8023815a008e17b80238282008e1078023861e008e72a80239cda008e74380238f8a008e7778023853a008e299802396f6008e0088023984a008e60280238342008e3b2802387b2008e200802384c2008e2348023859a008e2948023868e008e26c80238686008e12980238f02008e7d980238032008e1a780238cba) (ReplayFast.packedGroup 6 0xf24005c07300170254005c23d00173064005c12300171cbc005c0d900172624005c069028d001e00180078342001e6118007983a001e60280078b8e001e24a80079832001e003800b853a002e31c84fa800f4304003cc1d000f3014003c005000f241c003cc23000f000c003c1a1000f063c003cfe1000f306c003c495000f3ecc003cc19000f045c003c5c7000f067c003cf5f000f4144003c013000f1d04003c011000f2414003c8f9000f303c003c1f5000f02b4003c009000f3c04003d0b1000f3994003cdb7000f424c003cdeb000f001c005c63100170a74005c533001715fc005c21b00173024005c40d001702e4005c1d300170734005c135001700cc005c4d70e15001e14e8007983a001e6028007800a001e00180078342001e08b80078012001e48280078436001e2e780b280070014001cc23000723e4001cc0f00070024001c9050007002c001c6390007000c003c4a7000f1674003c907000f1b04003c5f9000f15e4003c4b3000f17f4003c5ff000f15ec003c00d000f033c003c4d5000f0254003c01f000f001c60d401f853a007e08c801f9036007e0e9801f822a0d6a00ccc230033129c00cc5950033139c00cc4850033301400cc3df00330f8400cc47300332d4c00cc5e7003304d400cc4d7004100565e780159662005614e8015847615ca006cc23001b303c006c4a7001b167438d40039846000e2468003800e000e00280039846000e4838003891a000e0048003920a000e00580038c72000e25980038692000e00980038022000e47c8003981e000e60e8003980a000e60d80038d4a000e551800380060036243800d8222003625b800d8ba60036258800d89aa003614e800d843600360e8800d84da0036322857280071254001cc190007306c001ca1b00070d24001c48d0007124c001c5f7000710f4001c1ff00071a6c001c00d00070254001c003002b04a400acc09002b01a4058400b853a002e60e800b980a002e008800b80160056208801598360056002801598460056482801591f200566078015920e005607e80158126005600a80199832006624a801980ce006633c801980f600662218019814a00662bf8019817e101200ac005002b241400ac907002b308c00ac009002b14cc00acc09002b307400acc05002b004400ac00b002b104400acc1b002b024c00ac345002b03f400ac089002b126c00ac013002b23e400acc0f002b04d400ac007002b090400ac48d002b07c400ac0f3002b167400ac02b002b048400ac303002b1c1400ac20d002b07cc00ac2c1002b16bc00ac17f002b08cc00ac39f002b0de400ac85f002b137400ac0d500e9002e009800b8022002e002800b9846002e482800b91f2002e607800b920e002e60e800b980a002e1a2800b8e9e002e00580159832005624a801580ce005603d801583ae00560908015843a00560d9857e80173074005cc0500170014005c8f90017241c005cc2300170044005c01300171d3c005cf2900172414005c009001714cc005c0fd00174304005d0b100170054005c5d1001716b4005cc0f001707d4005c0ad00173c04005ce65001736dc005d09300170064005c0790017124c005c0cd00170494005c8350017078c005cbcb001712e4005cb8b00170074005c0070017306c005cfdf00172cc4005401d868a00762cc801d85ea0076174801d85f6007607a801e8017286c005c23700173a54005c1410017002c6f54019868a0066002801998460066482801991f2006660780198032007613f801d8126007605d801d8b3200760f9801d8afe0076181801d81fe0076079801d81ca1da200ccc1d0033001400cc9050033241c00ccc230033002400cc5330033004400ccc05003323e400cc01300331d3c00ccf29003308dc00cce950033050400cd0c1003342c400cc0150033174400cc5ad0033303c00cc1f5003302b400ccf010033399400ccdb70033424c00ccc1b00333f7c00cc83500332f2c00ccb310033286c00cc00f003312e400ccb8b0033006400ec01b003b002c6f5401b868a006e2ce801b89d6006e0bc801b83a2006e111801b85ca006e178832e80170a1c005c2f70017083c005c30f00173954005ce6d00173a34005c2eb00171054005cef90017195c005ce8700171f14005cef50017194c005c34b00171984005c25500171a3c005c34f0017002c00dc02d003711a400dc2cd00373bc400dc6490037197c00dc25300373eb400dc67100371e0400dc0010037302400dc13500371d0400dcc23003716f400dc4a70037023400dc63f0037414400dc76d00373d7c00dc1750037100400dc04f00370bcc00dcfa9003715bc00dc417003719fc00dd08b0037422400dc785003706b400dc5830b7d006600980199716006660e80199436006660480198022006609a8019800a006647c80199e02006648280199cca0066607801983ea00661438019920e00666db8019815a006617b8019828200661078019861e006672a80199cda0066746801985d6006620a80199df2006632b80199d0e00663e280199dea006632980198696006679480198cc2006612a80198d1e00661a78019801600663a08019984600666028019801200668498019892a00662468019831e00663528019a0a200663b680199f6600664b7801997ae00666f580198006006620080198d2a)) (q (ReplayFast.packedGroup 5 0x15cc005c44b001715ac005cc09001701cc005c4b30017002c006c019001b009c006c083001b0ddc025400b800a002e611800b91f2002e607800b8012002e003800b8002002e31c800b894e002e2ce800b983a002e008800b8026002e360800b8af2002e2fc800b8966002e2f6800b8bfe002e2bd800b8b2a002e273800b9836002e0bc800b980a002e5c6800b802a1212000c29d00030004005c00700170014005c9070017000c005c19d0017316c005c0110017308c005c905001723e4005cc0f00173074005cc050017002c006c093001b0034007c017001f003c60c40178fea005e0d88016801f0014007c003001f067c007c8f9001f2414007c011001f308c007c001001f0034007cc1d001f0684007c013001f3014007c835001f2f2c007c765001f215c007cbdb0d8500361a2800d81260036607800d84fe00363c6800d8b3200360f9800d8afe0036081830280170004005c00700170014005c9070017000c005c1a10017004c005c01100172414005c8f90017303c005cc1d00173014005c411001720d4005cbcb00171edc005c00f001727d4005c00b001b1ed4006cb31001b12e4006cb8b001b0624006c08d001b14cc006c00d003709fc00dcc090037306400dc2430b7d00068608001800e00060028001920e00060018001833e00067af800183420006009800180220006482800191f20006607800183ea000605680019846000600480019e02000685880019cca00066db8001983a00066028001a126000660d80019fbe00062088001979600063db80019d2a000625c80019e52000614e80018a66000611b80018282000600580018c6200062e880018b5a00060068001983200060008dea801b0d14006c29d001b316c006c3e9001b019c006c7f5001b0704006c715001b0744006c3b3001b0b8c006c0bb0c8d000614380018b2e00067458001882a000677c80018cae000633180018866000634780018cb6000632e800185ee00061078001861e000672a80019cda000674380018f8a000677a80018ca60006330800190c200067d680018ce20006016800188d2000616680019de2000632480018cbe000602780019f5200067e18001800200365c5800da0a200363a0800d886a00363b2800d893a00365eb800d88020036845800d85e6062a005c00500172414005c90700170024005cc1d00173014005c01100171044005c29d0017308c005c53300173024005c01300171edc005c34500172f2c005c4b9001720d4005c3e50017001c005c00300170664005cc5b00170684005c8f90017303c005c4a7001715ac005c3fd00170134005c01b00170c8c005c01d0017) (q (ReplayFast.packedGroup 2 0xe609800386a2000e0cf876080030a74000c0010007001c001c0050007308c001c00900072414001c63900071b04001c5fd000717b4001c579000717e4001c5ff000715f4001c8f90007303c001c4a700071674001c9070007000c005c19d00170664005cc5b0017004c005c01100173074005c1490017) (ReplayFast.packedGroup 0 0x1816000661180018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000010000000102000001000000000020101000000000900220002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000010000000102000001000000000020101000000000900220002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000010000000102000001000000000020101000000000900220002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 45, 56, 59, 96, 104, 113, 156, 181, 188, 220, 248, 253] 0x2100000010000000102000001000000000020101000000000900220002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 52 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
