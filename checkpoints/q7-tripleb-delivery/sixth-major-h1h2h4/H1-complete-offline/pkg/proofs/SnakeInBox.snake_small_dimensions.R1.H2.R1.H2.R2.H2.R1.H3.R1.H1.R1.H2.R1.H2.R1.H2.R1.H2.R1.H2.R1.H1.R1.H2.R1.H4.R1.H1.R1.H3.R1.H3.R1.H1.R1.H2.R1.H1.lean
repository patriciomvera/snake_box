import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x10216d) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x10d1b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xea1cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x79072)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc157b2f4)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2cc53897) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6a054)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c63867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbf57723a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c64859)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546685d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d459895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5b036)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11d80a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1b435863) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce39471863)) (.fork (leaf 0x10f195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e88c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf61d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x10317b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x73066)) (.fork (leaf 0x1de2c45788f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc05792f0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x110a1f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc598a7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1aa33462845)) (.fork (leaf 0x10616d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbdd742e6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59833) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434859) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e80c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12789e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2f45688d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x72064)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xbfd782ee)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf61b43584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b899)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c59873)) (.fork (leaf 0x15629451883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc51833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x101153) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa25449815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11d88a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61bc3686b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x115195) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f89d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457891) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc56891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bf21d0c333066a095a1c6c38d11b20e7648682788733183456f43978212042c1364395951229f425043919136227c133438d95d2235411288d887130cc41978256870f0eec1e08385913225221c1cf971f4d0b3e1678dd686ff0b3c6ea437d859e374a1bdc2cf1ba10dc61678dce853b0a74676436b853a33aa1b4c29d19d10d9614e8ce686af0a7467242a18542337a1aac2a119b90d461508cda869f0a8466c434d8542335a151c2a319810d2e1518cbe865b0a8c65e4329854632ea182c2a319710bfe0058cb085fb0b4c62c42fb85a6315a17bc2d318a90bb61698c5285cb0ac461b42c98592309a171c2c918490b361668c1885af0b3460b42a598120b5c1528bfa85c30b5c5fb42df95ba154a16ecad90a890ace56b82b282c72b6c0b1414795ae051a020cad700810b6e38d86730db10b5607f8ae0859f372c0008dcc85871e8c3d287a70f5209e4447889315f90aee03e8072854f30bc618808d8b1e023457442a3996a0a2465b42a199a63354347429f99862ccc662429d99c20a4467140f19942327c6398b2d18e9039e64480e71915002e0058c9b1912322c09a800b05a20b4c64d80f118923164635800b05a60ac464d80f1193a32046418c7318ea319c62b82db188d04d662e8b2b18bd03c66458c89187e2c8c620400b85ba03c41698c5b05a231341678c3d059230b409a829f05420a8c153829d00163e947d18bbc8017002c5e5429d853a2f62153c2bb17c50a8e1538bf085430a8c600429f853e304209ac2c3183d03c616982d105620b241668c6f18e2317462f8c591892312c61f8c411872309c60c80f1054a0a845fc8bfb17ea2fa409a8be681e330246018c0501e20b5216ec2d305a20ac46428c8718e631d416c8c6b18b2312c16dcc37185e2c7461842d998ea31cc62e8b2918bd0b5e16b8be504f62f9a16bc2a117d10b5630c8ae085a7313c1478c5085a30ac41678c3a85630b4416982b1054a0a846058c0d180a2fe45fd8bf517d204cc5f342d3859a306a168c2c918510b3e16782cd05863072167c2c918550b36609800318290b26610828118450b0e14f82b1181d0a7e151829f17fd0a8e15382a317dd0a9e15d82a717c10aee15d82c31f463e845dd42c380162f2215dc29d17ad0ac614f82a517f90a7e151829f17d90a8e15382a317bd0a9e15382b11f423e7c5dc42b180162f1a153c29d17a90a9614f82a117d50a7e151829f17b90a8e15182a51f3e3e745db42a580162f12151c29d17a50a8614f8bdb05420a8c7cd8f9917650a8e0058bc085430a745e7429f853e0a847ce8f9b17690a860058bc2853f2f4414ecadb1799002e56b8bbe801300245b1800a853700245b0800a853300245af800a852b00245ae800a852700245aa800a800f00245a3800a800b00145868006852300145858006851f0014584800680070014583800680030004582800285130004581800285030004580800284f7000457f800284f32b7456c8af884db2b6c56b8af684cf2b6456e8af484af2b5c56d8af284a72b240054251958a002a127caaf0015092e556800a847b2914005423b947a002a11cca39001508de4c5800a846b261400542339302002a118c861000d08ae42f8006844f2174003422590b6001a10fc859000d086e42a80068433214c003421590a2001a109c82b000508464148002841f209c00142019046000a0ffc81f001507f640c800a83f7205400541f99026002a0fbc6a5000d07d6351800683cf1a8400341df8d3a001a0eec69b000d076634c800683af1a5c00341d58cca000a0dbc663000506d632f80028363197400141af8cb6000a0d6c5c9000d06ae2e380068353170c00341958b82001a0c7c5bf000d06262de800682ef16ec00341758b72001a0b9c5b7000d05c62bb800282df15c4001416d8ade000a0b5c56d000505a62b5800282cf15a400341618ace001a0a9c563000d053e2b08006829b157400341418ab2001a09bc557000d04d629080028267147c0014131800e1474002412f800e146c002412d800e1464002412b800e145c0024121800e1454002411f800e144c00241158006144400041138006143c00041078006143400040f98006142c00040f78006142400040f58006141c00040ed8a020022075c4ff001103a627b800881cb13cc00440d389a60022068c4630011033e2308008819b117c00440cb879a0022064c3cb0011031e1728004818b0b8c00240c385c20012060c2df000902f616e800481770b6c00240b985b2001205bc2d7000902ae16a800481530b4c00240a7854e0002052c2a50001028e150800081430a74000409f8536000204ec2990001026e0bb8004813305d4002409782e20012048c16f000901e60b5800480e305a4002406f82ce0012036c12f000101a6096800080cf04ac000406581560012031c0a900090186053800480bf0294002405d8146001202bc0a10009015604e8004809f0264002404980e20002023c06f000100e603680008063019c002402f80ca0012016c063000900ae02f8004805301740024027805a0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc1e1838ae68b432994578400980122b322cfca5f15e1166e4de8aea8b33299c578459794c62bc22beca6115e103f607e8ae081f703ec570449b89362bc22bcc62b15c1150e14085788a0b18bc570440b8c4a2b82202c0090a090cb6202840b15f50b36571872114421b5a01fc03f0a862b8a09ac32d026a32a46558ca1193e03c42be8135195203c464f8ca1195618ec6458c8f18f20b3462e85dd18bd15f656f811115c232246478c79059a0bde62e85e918bd04d62be82f71916322409a82f7191216642be8597059a31ec63082ed0a720a9c17182d70ac60b845f98b1117e9166617b8c890afa2b7c63a8c790b2e0b3209acc7318f204d4166459798ba02d462f45959b3e144c6ce45939d26134474a45918f962e3c3e744dd8fc613722c7c2e905de095a232cadf0a7a11922c3c943174625222c0cd230e4634921fac3f515d504060808ae08ac7158c60342f785ee324a2abc5571ed515fe2ab8f688afb0bdc64a42a7854e30ca29cc539188515ee574884112ca23522bbc84111b915d66b987ab1ae915ce749890f1d2915c66b987b11ae915be40489770c4603f22b6c0950ad725d4570456992ba13544a2886904cd159e17882eb1289159639881db04f2001413645299b6220246d744699b0235cc6ba8b4488a72b7c06b8b2501a90fee40287c887a7179c3e443b98fba1f2a1b9c45315cd0c360af83fe85ff29d45378afc85f7242c4838afc85cb0ee457842d98a6621f2169c5ab0c490b462348af08563039c27642a386e6243c57442a18aa20a7e1868ae6853b0fec576414584f614a2073c14507a62b8a071c8a71146099a05fce410646390a005c29f0aca0a7415082c919a20a8c17d82e500160ac416882d31962327c6598c5d05b2038c62f8c5d1942327c6178c31017e17c456f40e3986e312c0738c5f18ba328464f8c3f1882038c3088ae081cf31646238c5718da32040738c9685cb0b9463382ff01e231f217dc2ff01e20bec6408c99001632ca2b2c18319f50a7e6878d0d0aca33f414f8cfe8acb0b24666835506d60d2e0c18cf885930d2c2b282f719320b2417d8c828acb32bc17b8c931912322c6568ca1165e327a17bc2c918fe31f416c82cd854a318a164c2a505ca31a2152c2f70aca159c16482cd0ac60a922b3c2a71869159629c8c448ac7158c5708c050aa2300a2b1cc0300b630122b0cdbd000e36fa2afcdfb000a37f22aece0905e2382a2adcecf12ee3b322accaeb1e7a28a479d455795d63d9c2588f648aa73e1c14d8f8885fb3e3c0048f9085f70b9463682fd0a720b4462442e585f6154c15382e48aa714e462342a7985e0a9c56f80891861060e677818319de1acc678418395c633c40c18aee8a932b9c6f78ded05962bb22a2c08501022ba44ac8ade84cb35cc1328d748a7330fc2d78c408a6b327c65086530c9a09e2298c28f04d914be4ae853d10ce21f2295c5370db5085643f88850a76085413c4527915a160c2bc44099e3e1024790452582ce09e2291c8d315d114860278055040d147e032805f040d14762588aea893f127c578451b95c2179c28cc8050c49145e36a8ae2896329ec2588af082eb2b8431481750a2b18d413c45138fce09bc57145118c0609cc06d450f83c601ca286c3e307c2095a285c43b087a2bea284cae7061a0c4458a897d15c1141e446889704f1140e574884112aa229453b84fc85e32bbc1788ae68a032ba446c8b9f11b505d6570862902ea189227fcaed00e2026c1fe44fd91aa2ba227cc9bf15d513de122826c89eb09cc3e544f39246249c13c44f195d209e42bf839d11b513b61038b19041513a61788432885f2bbc21a8b4d085d016e02d8ae689c709e4002839689bf160c30243ed917e0fb226ec6af0eb21f2a26cc74f0e9a135e433826689ab22f426a420f841e13564338944899f1f8c26744d38fc61f2a268c91f123209e2267c6ab0b9e20143e6430b86162b9a266cd291a7d09266b982491ae9040e0818ae089931aac3e944c795de0f54225842c898712bc25884bb91ba2ba225ccaef07aa084e226842c841f083c109887c8967240c5ba8900885b10b457744a79e9e0a547a8449395c2041613f810489130414570448784f220ec46e40ff95c22c8407f447f9cca39ea23ecedb05263b72235cf7108d511ce5a884a088e32b9c228830a885310a47bd446b88523de2234c4a316821262113c227046221ea232cadf0fc6173c3034463842a086443d446190822ba222fc84515d5077657186d503ba1b4a201c1a9080609e222ecae708960c3222bcaeb108a0aca222c67504f100de5738451061900d601b803515c62b7c3f186ab0bb61f343ff4403880608ac43d4439895e127a218c5db1291100e0d4840288533dd414c8f76884f112c57644258eba1d641334423835a09e2210cadf0fc6173c302441f8d0e099a0d5c1ab04f1106657186d317161b4220aca8d152a2bf2201c22504f10f3656f87e307990fd64208a77137d0e361c68ae887e720d443e43f1917e1d5c2ea857887df20143e643ed917a099a1f5cae7061e2d24185430f861e2b9a1f2c29909b10f4e33d8aea87a31d441e443cf893a2bc21e6cadf12ba176c30243cb95c614ec38f86da843723e410d88fe87932a6c3ca43c782be0fda1e2c3d50773130424c43b592da25cc57e439d92120e721d9c95712a2) (ReplayFast.packedGroup 6 0x23456f467b95e212bc0f6849e83df07c40f7825687bb0f7c1ee82568cef06cc0e1c1bf038609b2287c07b0a1d0eb60c3803285eb0eb44b28ae885e70bcc17a82568cd7021c5744669932e266413341eb83d6199e09f82048ccb2ba44aa84fc8c4f1aac3ee87d08c3b1adc2f687c88c37098c101435195be037c58d80d885db15643178d7f0bfe0b3c6c882ed0c0618dc6b583511c42157431e8d810a523934303847f1b2a398473a832906ca388c71c8e4f1cc639dc3258e8d0caa3a8432b8eb50cb60df43318ef508523c141aa8f1705fa3c9c235855b0c41186604180da8c2b3bf478a46119dfa3c421bdceef1d860dea307ce991d5918367378e888c1339bc74146079c8e3972302c34f1c61157670d8e308a53386c71b43518a520d42171c2e30ab9180e294855c8bff35e46c645f99af2364a2b2c45b1ac515666a68d628aaf35346b4435786ae34fa0c1c1831a3515566818d1a8aa7060c68a45499a063452277c4ef0c3a3aba277c4ef0c363a6a277c4ef0c323a12277c4ef0c2a39c2277c3710c22397a1b8c3710c1e39221b8c34f0c1a38ca1a7c4ef05c60d3c1b88de089df152470e42e389de0b8c3048da489df13ac3038d8e89d7132c3028d7a8997116c3018d6488b7116c2ff8d4e88b70d5c2fc8d4086af0d341ab8d2a869b060c1a68d1685770a0400983890575060e18281831a090f0e39481d30ac90a3655e855482970a340a542bd87860af2022c45b00890ae626582b8864f13bc193416589de0592220c4eb08810ad627582b4854b0a9431342d7854a323c16b8559194d0c1615283050aa63242253c4a70aad187e30f85568c47129c31146638c3e188a330cf1d1e59197e78d8f2c8cbb3c74795465b9e363caa32ccef71e15195e77b8f088cab3ae41bf46519d223a9a327ce8f1d4d192e7488ea48c933a3c75246459cca39f2321ce671cf918fe7338e7a8c7b38f472946399c7e395231bc3691c4d182e3058e28859f366416746359b360b3a318cd711b0918be6b78d848c5b35c46c3462b9a8e3562005c00b1a6d18a60058d348c4f323c18242a58c4e0a94632462798c231ea17ecf7f05f90dae7be82fc86ab3dfc7c1434b9efa3e0a09ac1351a3d0b8609a8d1c801704d40058d2085930b8468341358c4e0d2c1b58355026a0b24667462785c2342a312c2e11a110bf67c082fc88533dcc21445579ec6155a311cf610aad15fe7af857e8c433d742bf44a79e72129a30fcf37094d158e79a85628ab73ccc2b145399e6214e21bfcecb06fd0df6764837c88fb3b1c23e855b1da911f623e8ee28c3b3a5c30dce810c3339b430ace5b0c233914307ce2f0c1b152470c43699bd20da2305cdeb06d10d966f3836486a337941a8455f9bc60d422aecddf069d15261b8855d0abe37742a48df08abf157c6ff455d8aba3832167cdad059d0ca66d5832885db36a417645619b4e0bb2294cda305c50dc630483710ac236842948db28ac315846e046099b16181e6bb86059ac2180e6a585ff9a7a17e669383579a260d360c18d00860b329416b41838ab2060c1ab834d198e328c1824183830633ca2accc8d0aa7318463b42a797ea0a9a1c1cbf3054d0bf61c182fd0aa63e3217ec2fd1f290e0e1c185590aa63e2a2acc2fd1f25129e2538f4d0ab23d0a253c4a71ead158e2b18f4b0ab23d022b1c4a71ea914e629c8f490ab23cfa29cc4a71ea50dfe1bf855b1db10dfe23e8ee686fb0df42ad8ed686fb11f4772437b86f6156c769437b88fa3b821b4c36906f615246fc437b8abe381a1b4c55d1c290d961b283690a9237da1b4c55f1c090d962ae8e1286a30d441b285491be90d962af8e0286a31574708434f869e0d442a48df286a3157c700434f8aba383a167c2cf069e14a46dd434f8ac23722194c37f065214a46dc43298ac2371a176c37d05da14a46db42ed8ac23712171c37b05c614a46da42e38ac2370a170c2e106d204d4665835085c3060c67b42d785ae0d941a7832919910b5e0c18cf4854f0bb429c82a705c60b5c17085628a7f14fc01f8ade87b70f6c57645f39e8a0dcc7a345f1933219c43a48296878325f457083c115cd01ce140807b00e5178640283d28a572b8c38f852a8bbf0a04057809500e5149e14085268a1f0a0428744df95be174c26f43f185020fc216dc2db15c50a1e40482868baf2bc453c899714c10f161e28af089431ca40e98ca1193e190431d856502462b7a1cccadf0c0e2db41cc449d95e212845a9849c81ff03fc08140ad851e02b22e6c4a115e1126624c8af08947128c57843f787ee2bb22e5c6db15c50d7e1af8ae88b93000441744fb93822baa14cc29915710a6e14d84fa81b7036c56f45c78c0a2b7a2e2c60715bd170e46d8ae88b83235c57441638d1e058a154c001055116fe46c8ae88b7b0a4c4c64139851204e21aec35d15d10d861b08ae886c70d8c574436786ce2ba22ddc28100e5035606a8ade81bf037c56f40d781ae2b7a06cc0d915bd037606e8ade806709ec01943f987f22bb2200c40115d90ffe1ff8aec87fb0ff45764467852a119a0d9c1b315c501ae001806a886b10d4577443388662bba14bc2890ccd001e003829686130c245734437886e2bba2dcc9c315d516de4e28aea8b6b1b5c57145b38da22b8a2d8c6d915c516b63698ae28b4f271c57545a585362b0a188c31115cd))) (q (ReplayFast.packedGroup 6 0xd24045822b005e04fc09c422b810e2b7c2f4822a84ef2b8c0458087105508ae13680b7018622c42ed85090b0d06ce0268306805f2bac144868f00ce22c454d884515be09dc01e822b036629a4017899701b22bb405a87ff02ba1f243ca85a90d35211645885db0ad2150c2d448378d92021c56f482f8d5616c2416cae7053e0c442848b150b0e179c57048298116139c245882d02fe021c56f85db12ba22c44a28ae7105213a2416cae3010e20ae56f853d079920a62258aec904f1ffc30e48258ffe189a3f5c75d14ba021c333cadf0bb615a22f4c5db0ea217a457187e30b2117a60bf813b027201c42c887df0fd6082a258c5ed07d902d605a85e915c108ae53c84b1010e199a0edc88502a608ac13c41d39a4634940e981db04d918ce31281351a6634c43bb85548a2b18cc28a4823840a024410448218d1e0a7233dc10d021e2bea251c13d02a204e21f1caf109460f8c33d850c89472bc425785cd094607a41c4467b871219ea40fc2cb15cd1df607883050ed232223adc4af06bd18161648d191a5a350c6a88d671afa36442b0855f05c6181471086071c6a392c7308e791cea192c74685f31d42139475a865b06fa196422484291e0a1e0478b846b1e4e156c31043ef8bce0fba389c6690d091706574875b0b811b262ed859087070e0c78c86610fee1b22374c5cf0fa5154e2a0877c86af15046888adf0e2631d42a984cd0eee0d5a32ac3830d91187e1c1861e8be71ba432a437b8be61ba41bd4539870614e223ec6e908f918962a086248c071bac301434f8a821bac153834f1c6d157e375855e89d7150415384eb1b250d9637583648c6f1bac31b42e18a820b82164c5410591060e1538541030504d62a0813485c70a9c375854105c5181615385410dd618122b2c541054e1592265c541054e132a1b8c2a70a821bac1b88e5c903b0a9c2a0855290370a9c2a084eb1b19198e2a082a706ad0d362a082a706990c162a082a7060903c62a082a701e10bb62f986eb07061ba4176445b8a820a9c22d8d688c57002c31546598706198a253c383094d188e1c186228ac70e0c2b1455b8706156a32bc5f30cb113962f9865686fb1ba41be437f8dd23aec1bf44c58be63bca224c5f31de90ef62628449077a0a0c2728404902b2b7c085803d01bd14de0ae813882eb2b84095854d02e914ae571852b0a6e1c7c40a481981ba2c3c06d45bf8b822e6c2df481795c202cc08045cb95c6172c40acb810a2d204e5778451030e10b2408cd7304c635d2405caf10ea22a6c2cf48078b4623f231dcca10c76327a3fec0e70cf208323fbcf291e1e3c4a3facf1f0ede3c823f9cf1f1e421fbe5088a1707691f561538541069a160426647c5810e022427e47bf90d21ef64aa89448f6f2b7c06c8b1901b91ece7168e510f6338d43d7ce171c3d1eb67268e170ab91e8621487938c4211ac3c0478d88262bb2314c7e3010e2b7a005c5410c521e3468887850efa002a3c6c2e100151e160e38cfc8be72bbc77483db1dd5150666180e719890e0e2f98aee854f0a9c3898adf0a820e0a374cebf1d7a1ba43c1c96b15bd1e067c282fc8efb0b2409a46bd8d7a2ba22f2c5e50a9e1a523bdc50707d51dde2c08cfe8eeb112c1fb4345868a0d0406b404b809600d401947719c5a38d23b7ca1b143209e23b4cca10222327a3b2caeb107a2214118859a8ec708ac10c88fa844b1cdc4428215044a23f2379c9550de51d86029840a8ebf2a6c55584a28af308ac10c8902881700ec01941418af20504205475b96da12ea3a5ca2915d51d265718a270cf2106210fc87f043e21f23a3c2c705511cde115821911f91cbe38d86810e311b8e37188848e570c64136472789821292339cae30e3619cc16d8b690b951c9638d827885af35cc3da8d74854b160469640f1854a03c416b4715807e14f406b4713870600fc15347119c3e38d2387cd230e6e3492386cf1f14363c82015c0db0056035a0e3cd23038e3492385caed053a2d241ff47079e023c4a380cd230e62349237fcd491aa11be66b987b91ae913ce74984f31d29075e3cd81d70f291bde25d81a909f91bce42181528de3024c05646ed9a461ca469246eb9bb2117c6ed46e99d7a0bd475f46e58b4623fc0d6879a8db71e8c36d46e396d2220a092c58504cd048e6508c9f0246049413646df852e099a36dc7a915f91b667458ea080eb01d42dd46d79d423ad236ac44b086d011602280408da70e7447f414f8b5a053c2d846d196fe145a367cf050d973c5c79342a3854609b2364c6630ab610a4310834b08d60daa363cd511acd06ae57085ab11fe086c0d585788d8b162c46f452d8f4e168c3cd41458a5a0512361c6810f4a1e72360c1f703b21e7235fc84102a721f40a98884890f2ba41c6839d0b16121a35ec39d04f220ec2e146bb895e126a353cae910822a1c27e46a58a7a289c43e46a18fc61a820b0c16102a617122bdcae9150e15ea351c7dd09911a8635587d48427092c57e412982fa084a093c129024e2bea34fc7c9171a1f3a34ec5130f9d1a6e35b86b504cd1a660bf82568d2f1ac435782668d2b14cc0a24693827e1a460ad81388d1b2ba42c28a870d111a2e5758a87108213ea344cae910821992342c8350b911a0e0be8ae30fba1acc3e9467f82fa2b8c35984d28cfb0f6c1ea8aeb14f215f2045c08b011b) (q (ReplayFast.packedGroup 6 0x2baa0d4cae700ce2bac576870b0896025c20883f704da207c001876f0b3a23f40d48542805f0d842738a59091e11bc017808d10ae251220bc41715d9109e1b0848f08de139c017808d10ae13521b0c48f08de00bc1b0885701190d8627385eb051217b41338867091e11ec245846f005e0d84258875109222534213899715d5109e2e48ae7084e1a3c033806d11e223cc57685370ffe1e5242bc9550cd60d22426c4d5128a21a421245a7810e140a046c28909ce122c2488adf0bb602343ae8a5d0ad108ce2c48278811b2b7c04685a704661ffc144861d07da2a6c53445a78bb6169c5278a4b12ba251457688671099023656f85db011a164242acaed089a0fda429caed089a0ffa208c41115d908ce56f85db14b6214c04685908197122c24880cb14b621540658a5b14aa2964526828908de122c248823315d6265c5768461082d215656f85db10a602342c8485395be296c52a8aeb0bb6169c4cb884d15d911862f685eb04cd105e2c8884d02fe2b8c20b81eb0e26021c230484d851204e429b868f10921ffc13385a90f291c4e04380890cc903f607d8b2501f91a460c286908693257c4aa83628467296c11985ed0bd619a4575423384661a7c3ff4233827e2b8a108c0e70b35032e108848f08f600bc1448233096217b42f58267091611bc1b08ae70bb62b7c24880cb10ce1722065c427108e2134347806700da2bb40658a9b0a6e112c3ff834907a21d4406085a30f3a09b400182790f4a1ed42764211891e11ec273802f051208cc25885ed0bd6099c245846f06c22b9c2ed8adf0922214438988530422109c347806d15da14dc3ff83d111e625544a64853891e11bc0178289046612c42f685eb04ce0d8443385c8909f1d44421ca9b14d11c4e144826715ce019c21388670b91109e3f5842686c317b414485eb04ce176c56f845f10662142119c02f09ce11bc248848f0e26210c56f823306c2213a119c84315be0a24273871307da11bc248823310a62bac0738a270b71214e09f8ae2846708cc144885314a22bac571828914f215a42c8826f040a02242a185a890a7214c3ae856890a72a6c534436195be0a2409f8ae315d620ac22f808906c2160c41c8266909f0a241f6823315c6213c2c8826f0fbe081404485690b52150a427c2890eba15a2421c853109e0a2438983ed08de124411988430e8a2a6c534484395c620a4043808915d2210c3324853909e139c389802f08de123c14483ed10a2255426a842514d22a6a428cae906ce2c6c1b0484f892211bc247802f14a2213c53b8aea909f2ba44278b1b06c2117c4288a7915d521464148ae315d6289c2dc80e703d61642427cae9010e0d8a389c02f0512139c237848f01ea1c4c527884f0e26293c27387be909f2ba44348569128a2b7c4af808706c5134e34b84d285270a4c57e47138e2603d4017828909ce11bc2478a5d109e214404387bf10d217a41b148518f7e2ba2427c56915bd1c4e4588712909720043ca48498ffe1872389ca9b14d11b9e02c84708bd3257c4a2429d853a2baa2d3c17f15c61f8c2c842cb809a03fa017c02f15d225545758ae914ee22945748841059502363f1813f15c50226044808c8adf1dbc001826c87e7013413643b98a122522165cae9121e12ea14ec4fb1702169a119c7ff0bd104f609e824309d907f6026810281972bb40a88139012e0a72017c02f0117109c573402f819600bc273846f091611ec248848f077210ac0458ae307e60ee41788289116207f45718745104907f6425806701ce2bac38989451286257c119895512b625d43338a2706be2b8456f80bd08be09b41cb82cb0d6214cc34a85b50b5a22040fe823d076a29ac37384f914b61a7a165c97515c22b9c026800315be0f04571856f0fd6109435584f508a600b418482cb15d915be56f897515c22b8c51388b10d0a109434f856f0b5e1aac3fd84f508a600fc2da82cd0e361054424484b840a144c3a887ff0d561f42424c4d111f91a164cb86848e2722c42f685eb04ce1c4c3f548458ffe1f443a8483780b22b821f9c3f30e8a20921f9c13d027201c4103408b87720fcc2ed8adf105204fc045813887e722c4178894512ba2b7c09f88290e8a04e41f98590905304fc135820487730ee4571817f0865199e2ed895d12890ee61dc85db15be1d4433387dd03d601a421946678cce1f443ff468590ce1a123f5c84d07ed0ee633387eb0e8a0ee23f5c7eb0fce081403484328fd716443a846678d6610ca20ec31f15f5105e3a287dd0b210fce033808b03d709cc10240d3807e1062065c02f09ce136c270846f091611ec248841d0836105c0f58ae301a617b42f580cb0bd60a242f682670bce2b842ed8adf0bde04341348aeb01b60d44515895f007e219c1f940cb8512099c0658aea81a72b8c33340cb9162219c38980cb01a60d22333c7510d3e1ffa2f4c7510d3d032e4338713019603341a440cb95f6032c426882c8693213420042778bda17ac26b408b81162baa0f5caeb051204fc09c88b1153609dc3ae874503d609ac3334277916204fc13b868f14f229a44cb8aed0ffe05743ce83c90eda16a434d87d084ef081413585130d922b7a115c8090f39022e3478a790e8a22c454d8a6915da1ffc0ae83c90b521874334402f89ce11bc24584911052107420d841704ee0a243f588370c52) (ReplayFast.packedGroup 6 0x18ac31882cf0c6e38b471c863908fe0b242aa8f2f1df23db41a682ed1a5e15646a185ff1aa2180c6b3855d1afa36442b0855f1c3e1ecc71a8e631c9a39dc730864b1ce617cc74684e51d420d7475a860706fa390472184490a0e182c787460f878238b45738ef9118a010c02b82c90912045c40885951a72352431588b51cb202141c48e7f041215ac4ba826104b235745708c8b0c5e014c07882cf020618cc2aa8637016235146398d55069a35ac6978d811a8636546a883291ace0d946be8e231b2238e42b086390abe387c3d98e351cc6190c32485f309ca0bb42ac85ff0c0615747268e611cf20d7430385458c2a03b457d42ed869a198c26681c71a210356246846d00ba01045718b3100ae04fc4af854512ba2b7c06a803b0712255457442a5822e0c1424488110b2a352431582c90aa6225c6a28d550aaa0a946a18d5105d91226307857315d10d7677c8e751d1a3a8475a88b8809f2b840808b150911010e0278055041101065a988b50d561ffc3e480430d561234451846d11b223743f387e311262b7c3fb878112be114c288853f01620102021c8d7128901064af8021003201044aa804315d20d7415c832f0567117c15948e39d3a23862628eb108f923763e687cb172d228e02e86ab1126236459881a111b62d4c45a845312be228c4a248db8fc6147a449c08111262b7a46ccb53116a2b844ba85868f03017c3c048d790d2219c43f48d59cea39e4746864b1d4217cc75a84e511730df42248f050416131423e88b91d61234e43f87c891a3284479048c792aa159a462c05f00ca0822451c86910ce228a02bc05700c20822449c7e311251c9638f8724914721fc3ff869e912f1604698456b8042006427b80ad012615aa43fc74f0e9a099a3c0c0650f011fde03087818412144c44946d783ea09e2330c021003e006427b86f08c1f3a4c1bc8e94822f008400f8ca1193e048c08b8adf0c762b82305caeb1df21c34782889684173be47808f190cc21964214878108d618843fb855a80bb1234236805d04162b8c43f86ab0a410bb66b387d505d9181654185a48a43144c28fc7cd172e1f2a072c4491d161b5c1be405d88da1234462848d08da017410280e51a72352440882451aba018464f825904c2082c571851f0a420a3c5a984771d52123c7ad8d890b2a179c2ed85ef0a262b846458c7518ba03ac30783c10202040c58986ab11462bac77c861515c616046888c5d18ea327c67e860b0fea3cbc7878604914736246ae848d1a7233f45718d110b022d4c23b8ea9091e3d6c57d8f2f15da102478780ed1df21812307c46d091a179c2f7820b00ba081428988a30bb631d430748c589da176c56f48b99d3a39fc743460b95c61c7c29d85ca8c0b03c43198d451aaa35ac1648183054a350c6a884691b2a0ca41b28d671afa36442b0855f1c4a1f542ac85ff0c06388471d834f1ca218ac31782cf0c1618e445a8e591cc6190c7498f6d1c5a1812076ce41116e390a075c0ed01d6040230ace431c820c74573460f96a622d472c85951b1209146ae8d49091a34e462e8c8b01e218cc6a28d551ad6082c67e8ae300c2327c1648183054a350c6a884691b2a0ca41b288111ace35f46c885610abe38943ea85590bfe180c7108e3b08da147c02e894d1c2e14a47288e630c5618bc167860b0c720814072825904c23a4c23b8f6d1d52123c7ad8aef1e5e138473f860f12aa39aa307c47f0c9239dc2f98e8b1d423ad41be84490cae0c865738e2d0aba39347308e731d0e3a74758847d098a3c1c30a837b0c1e18243038e411c860c741908afa916f0c8457348ad8c1e0dea451cae30f261d3443384608f271aac3ff87d08c2b3c0c78c86611df2196430a84291e521e4a105c46d091a082c456805d040a09ac451420b96a6082c45a8586915b13b4451c5db15bd082e246846d16a62ea4456805d041609bc451805d041609bc4498545128a219c34d48ad891a11b4102826b04de2b7c5a985910e9a1d3c44748ab90e2390a451c74f0b21225e32d8f170cb23c9c21487938ab61e4a449c7cd0f962e5a447c66709af21a426b48878ff21f6c3e748838f922ddc3e8464d8222193456f47b98b461ee43cdc79b170a1e6240cc81915bd21fe102805d041521e66ae857510ef359c6be477d95be31d43be486f8c6e365431e832908fe0d943248e230be638e42728e4f0cb6398c32c8e7708523a2c3c08ea108d621b675a862106fa21ae2ad86cf88921b3a378c3970de113de12184f690cb0cac25784a481730fdc05c83fe90c72bac33a84f890c31c6c340871690bf2bc426081e509391d5e2d487570791217645788b304cd1eee45985a90a8515c66b98d750ae21eec57e485b84ce10942f587c890b30434087832d072d207e2f3866a88d3360c2348d5d1acd1ef64aa88a50f7e1354133466b916225d42c3459d878222c42c344b1914a1ef2245c2d70df209e2213c40f15f5108e56f895d0a7a17121f7c27307dd105e40f8aec86c3075c3cd842311f900c6016803101a906a605780b104ad032e2248f04805f1d441b0802f019604fc571402f95d622c401740cb8d3e1ffa046c7e114461692017c361005e11bc04687510922032c53c8a770cd607ac2c840cb94d22a6a017c42706c211ec245846f011a1d4406582890922293452c8a55005e21a413381a9082e)))) (q (q (ReplayFast.packedGroup 6 0x19965768459078d11266cf826f1b3904d622481350cae346209ac1351a61195e6918d25167a3442323c6690dbd190628e8a7706c50f66320864704f107860f083d90a6d190e59f82028bd30e8c2f446338b560502318c7ff0d721f22316c95512be0d2405e835e878f2bb426083c6828b21a40a2461995e20e2435d460f87aa1b52305c181016117ce0d4817a8b6f2bac27d8b9d0b6d17be573805907760c1a0e2c1c503822bea056c5830a85015e47c8ba511f5010e02b88c5008602b22f2ccff07ba2b8c6968d2f038e34442a445dd9066038c2e445c58ae63a722a8cae30e3619d42d8405b8aa2016c57045bf810e08122cac83f0b8115ae41a86a48ac335cc12f8d748abf18c43168d731aea35ac5a28d5c84a32554452894e831f17140c785c68427094410945418a3a29dc42f42f795c2322417b80f089df390444a8e4286f717cc1bd437f86fe0dea272c37f09c913162b0855e85c30b846984449826a34ca1bdc4490cad0da62248f0685e70bcc74c8eb2854f0dec37582a70a8213ba1b2c3650dd60da4714447d86ca38921bec3651c450bce23e84c484e73adc1be426f84de2b8c13987f115bd09ee179827a832f00540cb455580421bc22a9cadf021606a406e4513900a1ba2186c6ad0bc905d60908174816302c43b0412982522bba0bcc1790d250aee57684c1061905ee00682ba80a301440bd446d917a1a12213cf1f1e421024213440b87b21a421f8c5bf15d10abe22f8ad7055d0ab622f8ad705590f763128554879716a41f8439b92b217444a443858c322b7a080c73f02010d7653e859686432a6c2cb42e38a1a0aa2152c841150e237a145c5db0ffe1d44350428787aa2bb213dc2f112aa252a112ceb506f9065e1ee8746820316143dd40eb87760e6a02ec9590709009602085db091a01045be8ae1016a00941e0805d0042007c2368adf072e03540218b3101d62b8a05ac0b50bba2b7a075caeb144e123423b8b5300822df45708025191624a449b83c100ba008400f88b51eda34e4754848f1eb611b46c485ed0bb617bc56f839701aa16bc02180930a2635743c9887f106a22145988e2d18ba31d43558aeb144e3be470b80e7051e396467e8f2f079616c43fa871d0e361c8413c82250eca2a444468f0f076a39041528a831cd5039642086a481ab2b840808b13020500960208489022e01740738811051e11dc7b6848d1a722d4c754848f1eb634440128b3115c62bac5138ef91c2e16546a4862b05c2225c6a28d550c62160467e82c91a3234b46a18d511ada11a431a863716fa322c4948937116a39646c485db0bde144c3558d9518ea31741e585b10652132c22d871b06ca17fc6be82791c46180c6c8883d1c5a15844428e390aba157c28386390f66387c7208e630a52392c30386431cc23cbc46a40458be61392012c48d08da2314021805700822df41e0805d0032035457784e10bb617bc56f810102060204104856b01be096414381a10a7e0094022828a81ab34445778811091a34e46a4862b0aa635146aa863119fe0b2468c805d15c604fc77c846d118a015c5a9804116fa322c70b8489022e165445a8e5908ee3db4754848f1eb6138426d8d890bb617bc1678adf18ea317431b8081069a08242b580df1a5e098412c8d5d032e00ec6a185451ad6348c1c48d511b020b8c22d8e7f1cd236546be83291b2238b41b285610c7a388c2af847f1e5e38e470f8e4f1c6a398c73b80e4808301742468d3916a622d423b8f6d1d52123c7ad846d18be01045718cff027e2cc402b88c515d63be406a8945129203ac13d8aef09c2136c6c48f2f1c2e219c307835d010208242b5826304c2096443f83210b2103ae5778b53116a03544a2886700ba01045718ef916a604fc1c488b5091a34e467f80d5128a25244ba846d1662015c4628d8909b6010c20580eb15d611dc7b6848f1eb6385c1ae8869010221fc104856b0b22098c13082590641102e5a988b501aa252402e804115c604fc1c489451df22bac246846d1662231402b8cff08ee3db469c848f1eb6362402482570002385c1ae886901022bbc104856b09c2136c131826104b221fc190859086bb2d4c06a848d08da01740208ae31662231402b8cff1a72123c7ad847715d2385c1ae417b816205ec205455399fe154c1648ae31a6234cc0e38d111a310c862ca8d490c5620446ae862f059e18dc73488b51e5e252471682c918be122408b8e591d5225d464580f10c6615546a28d551ad636046ca832906ca388c71c863908fe0c844a4894510d2219c43f85fd0a021eec47388e9111e1a1c3cc432198ea0d341768d2f0ab2350c2ff8d510c06359c6be8d910ac2157c70f87b31c6a398c73b8e7f01cb19242f984e501ca0c821aece6915d621046c488b5128a3cbc4338869129238b477c82c918be122408b8811051e16546a4862b1cb23db47548adf18e60c1431985551a8a355431882cf0c6e0d746ae887f0ad6164444380890fd2199453f897519160d341768d2f1a8635446b684690aae36546be83291b220d942b08e230abe38e470f87b30c7238d4731863f1cee192c2f984e5076a39fc7458ea11d6a0df42248f050416131423e8eb11d3a3a1c7398e611c96390444a8e4286bb317c1ae897519150d7645a8e590b2a352463983050c6635146aa8d6b1b02365419483651c46) (q (ReplayFast.packedGroup 6 0x31ca250c4cd05da128469149959d4239cc1128e8706fe238c1c149939b2a0ca24c8cf1f08223c824c7c73b0fbe1f3a4c6cd2d1201122e380848a931731cc56f8cff15c6133417686ed0a6926261128e9d0196238410543c3878634924c3ce4b122126162a484cc930707a40f68256871f0f041c7894c930339a431f497f808a08944a1497d840e2cc4104497b899a354a448c4cd0ab113be7208e4309de224457e457f91de35f4266881103a511ae2bf846a92f3388471a49779d0e25c672589111ce525be72083191c851eb63d6891090db23e42148e7706aa3a2c17e8ea110da11aa4b5c505000a122a4b4cd231a4a074c147872891df354c477495181963d6c4a84965898a354c6c888ef9aba21e46b388ee92c33a1c47149599b2213122ddc4cd1aa6359a03bc0770b75254e112865b0196254678b8f270ab61e8208ec11d15f5250e32d80cb0d971b2c303493d908229dc37b476f9e3e1dbc79049358e3619d42da493384fa0b522a5c397009d05162a58144925f20141fd8b930f991af670b8370890f1af45b78486925b12a42e6492b8aba11221f8c90d07e103f607e8ae0924f1d443c949258eaa248e3438296924316bc02b484d909a1ce248cc5150731201e486880692271d3c48948d99a222362489c5a90159236640e88d891ef0e742c485008b1b163447b48d9899a1ddc17647ad9c5a388471a87ac8e531ca4398827883c304fc0f045059ae623246ba41758a2a05d42a68b730a09235e4ba894e917304fc09c46bb95e20cac35d4893851e09e2310c62108d517462e8897512950e6e44c8975073521ae13787ca8cdb22e4449463f91ae236431f439591ae2364336438391b20da41ca838285db22e443582ec854f235c43588b9054d082e46c820a8fab23641c1435790d622e41ab4655917221ac3ea460791b21952224c8d70c0d0d3e45c886b08920d3a275c86b117213aa322c8d70c8911fe46b847e830721ac0c1456590d622e42b244cb90d622e4265481d90d6207240dc86b1172206a331c86b1172198a1a6c86b069903c643580f0899b22e4266445b917221ac22d462b917218aa005c8b90016351c6ad442991b210a2235c8d908d5244646b8e60920b22e46a249019172350a47cc8d71cc523de4b186a686e322e446b886b1c5a0dc23d0c8d90c461e8247ac2491ab91dbe208828f0edd07565748aeb108206c413380e302da1a220d8c1b103aa13e2477cd7f1a92156227ac4f511db29dc0438ae891d7096c57d45f98bf21312472c0c7013609b20a8c841108504ee0a8813b027123667b68aab1edd235e72b88b51cb123566b684688dcf1b9c57348c984c6097c13648b99a721d4c69d48a39c82223472148559d42215234cc0cb1e2d06060c08698912f256446f45ff8bfe180a2ecc5d912ba21a44a3489390d6160457181d3022e0bb2437c86b15c2322c3b4834c907f23f45d488fa8efb176c41f45c984ce21742e4430590d60c143be486b98ba02d462f44419aa6359c220485f86fa38e2291cae912c616342914855844a21aa426c7410e86099a182c30501e218ec645484395d2255425d483f8fc61f32186c869061906560ca85008fef06140c383a08fe306040bf83a08eeb2bc41ea885e8eb32b7c085871c8e731f7c2c844ab898a35f46c843678956167a02fc35f00be0d9a262c44909890a9e22482a68c071124301432988920ca231ac4490c690b3e22482ce86e311241b844ab972a166214dc4ab05351c7656f803d06a117c634385f08daf1ad42f046cf95de0f5421944d990d21362336c4491aae157c6b582cf0a6221ba323c8b11085171e56f89630a7a171a31fce1f1c7615bc31c8e630c7e39dc3248e8b008a3a8432d82250d9e19522b7ce3b0f6514c66c084690aea1bfa27ac51d14f20812208c4110f1a09b21edc3db15dd120e69187391a4911061248d7c872b3be478042db8f1a15ba0dcc14f0dae16c20c6c8cb1192166a0c5c8cb119213e20b9c73b1049029e486817311fd029618c853081472b9c3ac80890e3a0cbc574801700220e844aa8aef092e120c23a88b5014602940538001103e1cfc570877515c61aac576844b0d4213d40528ae715de123c00080a7002e00441d0832f116a125c23a848303721c743ac877515c6028c40f8ae115da183c22586a1019e1d2c26386ab15d2255439f80890c8e062c1ca866d0fba053c16d8486831708143a58017002209c40c5818d088210fa27ac4610f7a0e1c2c28307009a13d410487f1089613dc06284008fe31ffc35487e78d1e1d5a323c0e70c8e266457547819c82390c05f872a8eeb123c0528aed0ec32bbc3078b39098d1d66197850315d51cfe426875908c11c8638c871700b60dcc183471d8e3a2b7a323c647052d1c761978ae9002e00441d08955116a2bac53b85031082160c25d8a7712aa176c218884d0f7a239c4cc8a688de31f643f28afc846708cc57446eb8e3a1c841da46e9800a09e22b7c4110add0e3657686a9089601e4200423384660e3236ac7510c61198604086608b2b2ba448485948d531dd4576464795da1a3c3ba424781ee041c354866f0d0e191a0dccaef0906123c05180a5014e2bb442a81b909710906123824115f51ab6049804e8d432b9c1888b15053d1a4e3eb87fb0fa11a4672085071c851166573845900b20c1a342c687052d) (ReplayFast.packedGroup 6 0x27d41688aab15d627f46c4876918ea322c0788625026a002c7ad842d086e05f467e8a030caa355c6a9855f1ada11a4214899306fa22647168e390c722bac2f58955129a135c33788670d2e3cbc70b80b50ae639fc7548d8915be117c26c845711de256470f83b113b215cc73f8ea906a603a47348615132927663938792935b12dc5764939882e027402b82570b5e01ce0f680729207020406f472784de1f04372852595be036c38a839710f616d414885790a490ec670f8f0f1c7218e477c8087010239a431f8995017e26421d7cadf01b61c541cb89d910f503a61a980e9055a0ebc15c83b0862728bc57089f505a22bac02c845105d60eec07589fd0626257c1d2839f14622b84059845f1556240c4d689390c1e221445b8726935b226457080b300ae16bc07d88091455240e44c8ae10166250449d86f31206015c1ce85af052226b251cc2f10d4928de26b86a4946b28d457540cd95da0f542e68853095a033421f477185f239043b84a358cea28b42cd429f815202ec14f40438102010a519c87b02ce16d2518c417060d28be2f38975100222644aa8a2a945b07640fb879694571a7c26c894e945314fc43d40e3974e229c07184d705b128865758a27143210fc1388823028e081250cc26b03460812506c1e903da163a505c39d141314ec43d4a0786b20d0c24d4a058ea6200434f494b92aa135c4a548779aa221dc4ac4a0387ba16044c64a0190020b4a4fac6ab13e927fe4aa84d7071d259e5708967062702a405d83128d5b2b8408486ac93fb28ac21b49f593ea17b42f589cf15d527ee05480bb0611273e3a88669139d27e605480bb0d4127de33289bf013a095a4fac7510ffe1f224f9c6b3085927c6228881313da10b24f7caeb025a04c433a81b90b3527b60c282568e4f2bb425b84bd1265115e0f28aed0576199439380c1019a02742568457087e0ae422149eb8bb61f2a4f4cd7d065126f6324893d1379279e462826c86e70dcc57749e595be31d44374523974a148a4f1c5ff0aea180a2b2c6030aca15d42ff49e1908221f21f1c3e31cd1277e37c88f990220f0a41dc7ff04de1f42407c781051e1a4231acef9120a3a2c327804511f1122e6a48d5d12021b1c24544498f0211222e0c5ab11fd0d561aa8232801325cc551880f00110b9e173863486ab20ec2e0411995c2322c08c411d95c2322408e42fd86aa0bf23e9c7df0bb61f4a4eec28109ad1b0e3ff873b0d85269e47585fe90cb0794432411b823632821f8ca8707e1162e2fc857487e3162c1f847a58dee076c25d4175824205d2251c4a304d909ce74e827281d702cc07545df88fa38e214dc9a70d2107c60f885de84eb09d414d46c38d021e9436146c5921a1b120cac1950f2d1b7e34d86de93b72dd43cf417f82fe22e24ecc2910a0d26ce2c489b2823335746a48d1119fe31cc182854902322b7a4ebc589121a237a0f0c17f03c121ae4358204823319b42ac811893ab141c43d49d39c42385c4e2436b8a3a29dc24d434b86960daa4e8c7450fbe1b222f8c5f113711f4e39d87ff0fa5273e53b86468d871e7c5ba86c290f321e44ac44398d762d6421c498996b2126a08cc5ff05ae20444c48ca1193e14d408c80050a09144e3ef8512939b03c42a449a59c9e24122bfce7f0c110b961d082e488730cac21c448b934a15fc6be84cd000a122a4cace391c9e19143248994939712bc0438208824f32840938c9e925b12dc49649959c6a24144c38e8b132915ee34d892e81b3037c06c8351011215ea2f8c5eb08c21a6c2f849c387522062451cd1119fe2b8c4c389c5114625bc4e149c99a9235442ab89a4938f3a3475047718ee2261a4e2c529122238b42ae49c392d2132c2ff46039a92132c2ff88f50c0527064aa884316de170a24ec4b709521272489c5d3122523ae6b98d7504ca23aa4c4ccff15c617fc30186f907870f0c69149819e3e0b6c79047299a461ca469248f99ce62622105c36904151d561c489808c6b0ccc3a345f3802600542f945dd90ce04542ee4247822a1d5412343658c6a0d92167c2cf06c918de31a863688530b3c31b435588520d521a5c4290695191647c8644927b23e473c490591f239da170c2e1120904d609a89048653365c19449019a5e24021cac00b072924d649a8ae2906f24f4574460f95ce0f044ba88370615065e3078aee802300440cb459d877616722aac01f0aa916362c68ae8828f039c0a342df80b60b7a472c06511c9110622088ee90ab3a2c42a493395c219ec4998afa85972b8408582ca937f01ec2ef43d99942327c1ec8122937b3a2c4a9484b8b56212a4ddce7f1d150aa616082a892cf0e5c16a4077811e01da40dc9670c09180e40d860293133a847438988930339fc4c04953808a3a844a94921955624824dcc7ff0e761f224dbcd7d0bf126d673f8e8689d7039c102417595c204ac0ba44c589d61312365c65b0d9526ce48685c2936313342ab49af8ab225a426645e58bca2402488ce4d122126b61cb80d493571ffc44149a98aea35f2250cca10232327a08ec4cd0942349208dcc9f023604724d3c2910f01128667f84a115c50f6600283d88c7731cc56f8cff15c62b84644863b05d90f4e40083d293170da478b466d98e633fc4c584cd000a19b24d2c8ef049235f24cec49108de08124cdc0b50f910bde17b83050162))) (q (ReplayFast.packedGroup 6 0xad419d83390092011c26d8b5b09c2033417c8aed15d600dc27381cb11520d0c05082af056a0cec19c828113fe19bc3578955145e2b841c3838f009211444fc8b5b15be1da463a8c8b01de33f432a8e17145e2b8456f8d89191603c4312813518ea1da40c184e91aae354c6b6846913260df4005855f0852072c454803709ce38b471c86390686028415782b506760ce4024801316b627d47ad8325033903360818aed021e0e5c0aa80cd10a503a6720860f105a1b9c31e894d15da11fc0778f2f19fa19546a98d6d08d2264c1be8e391c9e18d43b88e1f12b223bc13f815f09260aec11f809b072d033606880bb881a24ca01bca2f15c2016405d847115be02ec7208e17145e2b846c48c8b01e2189409a800b18ea1da40c184e91aae157c21481cb0686028415782b908860ad419d8aeb144e15cc73f8e6911523be402c89f51eb60e2c75483391c5a00dc0f6863d15da3cbc0cb876108fe33f43248655008a354c6b6846913260df471c8e4f120a3a2c750822501961f5478088e11d3a3a1c73987711c3e256447784c102be033205dcadf12aa072c1a180a1055e0ae422182b506760afc0a588a9145e2b8402c845101d225545178ae103960d0c05082af0572110c15a833b057e052c454845107160edc19c801303da00e402480bb07aa2bb2074caed07aa03a419c801303da00e402480470206043c05d40e987aa0cd44f840bb81762b7c5758a2708be10b421b817d019e03a421f84ad04e228841f883ae82f307a40bc41cb95d628bc4fa845f08a20c4c27084e716b6136c6c4832705e20bbc506841b08563cbc4aa8a3915be255422f8aeb144e22147548ae100b239fc44c8945071e38b44fd80b508ba12a41848aed12aa117c5758a27110a2b7c05a845d095222642b98c8b01e231d43128ae10ed2060c274887d0a7e04d478781cb1aba09fc35682cb094627da0e5ce411c2e3be45758f5b08be072c1f383cf0a3a0d643d28e690e1a0e520e5ce4115be3c7c1ca8e6906a61edc1cb867b0396119a274ca030f0a2632254cae100b222dc18e893288bb12a44d683ce87633cbc2ad432795d6117c5138955064e1a9429785db1132244c26c84d2864f0c4c273889912aa0c9c18983b115da28bc56f889912aa2bac51389f508be02d41d684d90f262bac18984e70bd6117c4fa8a2f1132289c4aa8adf15da0ec405a83ad09ae19bc14488670d2e3cbc49b8ae10ed231d422889f91c5a385c2b98e7f1b123aa45ad8c8b01e2189409a800b00b23d6c13787dd0fca1f646a48d550abe10a40ce841709662434485890708ba243470b80f10c4a04d40058d491aaa157c2148f2f15da2b7c3b48c7512aa2bac51388990ae639fc754845f05f203bc7208cfd0c7a280c32a8d51139235b423489591326387c1be87710ade191431a8e6906a6021c466802b01b614942cd8109072e2aac20884e888bb0fac22e845f00a21b3449c887b154613c222eccfd140619546a889c91ada11a44ac89931c3e0df471a8e390ade18e432286b31cd218d44c388ab126a1a42193c94509b21ffc34f414f92122434575814f0b6206e41ce859b0e6a2a0c17d43259e5e11444fc82b3056e0c9c5768adf1c5a2bac5138e170ae639fc7548059060e117433283b701de23bc2d689590a7e21c44558e1f0f6638d432289870c6a39a41a980870aa61edc1928397080e05541fe46b395be117c1a98087075d13c644a8afc89d30554429419d95d6139c2f584d70cde219c34b8f2f09b224dc05a8aed145e2b8456f876918ea11444fc8b5b191603c4312813500b227d47ad83070cca0edc0778cfd140619540ce445795d619bc49143ad89b62d6c2708ae100b20e3c442887d07d622dc29f831d126612a425b83cf03d207b41d6825687632bb45178ae115be1da463a845109ce22644fc895515d62d6c64580f10c4a04d402c89f51eb6000404e83070cca0f041c783b7070e136405a85eb08c23cbc34b866f01de33f450186550f26067627388991c5a385c6c488ef12b2387c71a80b51aba2b7c4aa8aeb144e15cc73f8ea909b62d6c270800b08be09bc3ee8d491aaa157c6b584290a6215644c9837d1c7215bc31c8645033a18d47348353010e036c393839715560e320cece17130e271407689a681df0edc56f895500b211440be84e901d206740d387b701de0e5c0aa81bc86270c4c1ea8aec86272bac22f83b10626255451c431388a22bac4fe83b10fc6117c4b1853d13b211445178ae115d627f422f83b112c614f44fc887b13ea0b4455587e300b20c4c2ed8899085a10dc409817d030a1acc2d6845703ba145c337894b0af2059c44684f093b3137c2978a370d2e10b4337817d0b590ec64fa82d115d6117c56f831307620bc45068a0706d62bac513895511322aac25d87a5129a23a433a859b15da07dc0ec84c112071e5c3cc8b9691a3234478f43b1876227d45178ae115be114457589fd062601642168437102627e40be818508ae22642c3488d9132281c3a987bb0b52233c47f44578782183c18380cf013a0acc12b82b903da110c24d84ad087d0ec65178ae115be02d44fa82d1155622642288aeb13fa016422f895513f20ec41e0860f126e28c4379887d110a14fc18e88b7111a0c8c57684bd096e24cc403827104f20a441cb890304d90ec62288a2f15c22b7c18989f91c2e) (q (ReplayFast.packedGroup 6 0x289c77c82c700220cbc128882d0dee141c50487f485732bac03984e70bd622644ff866f0d5e0a240e58ae1076e0f0470b8d89191603c431287690bb631d40c184e9026a355c6ae8d6b0a62264c1be81851e5e002c2af8429144e255442082d9139e3d6c05a8f0f1c5a15cc73f8ea909b62d6c2708ef90026114428e8a87134235247908d511ace094405283270a3a03c4312813500161da40c184e91aae157c2148f5b0ae639fc0c3817d01d233f432a844112b20cec73488cd071217cc1e785af05710c9e21982e712b223bc6be865511d610ec67e42e79a9238b471c86391c2e387c3d9833b1c6a19147348649010e011450c865b19fa196432a82fd0ab218842a9832685732aac47f40a589ce22640e58ae100b225545ad845103da11e44c180e900a2012c019853f10f616d40b3839d0966105c10c882d071a029413c42519e1e2bb46c484e71d522d6c70b82c700220cbc23b8e69071a203c1ca418595d6289c03984e712aa210416c85eb1132072c570805908a206142f5889913fe1abc3a68456830b28c42ee846110fe1a5c22b407395d6289c420895505b201cc128818507aa2bb2128caf114ee227412883db0afa1d740c6425195d6289c4aa884105b22bb422881cb15c201640c682810bd627c41c382c7060d0636578842b12aa2bac42084d7087e25320c2caed15d6289c4aa884105b2004c0c289cf05020b9c4f8418595da2264128876900e625545758a27108211440c283c70576079426082c70b9a147425786f710861a24487866105b6063433a866f13e2277407141859eb638b42b98e7f1e1e2bb40d88c8b01e2189409a800b1b123aa470b8ef915d6004c2288d5d073e176c63a81831e5e204c216876109d2061467e8d570caa157c6b588ef085214c4194895906fa387c71c8639057238e431c8e171c3e3c3c5768ef915d6260c1638011065e12043aa8e69071a1c3440789948573186473482b90c7d0e7e7ad88991c5a15cc73f8f0f15da06c464580f10c4a04d422889f31b120164754895515d6385c77c8387128a161c18384d912e63cbc409842d0ec20b1c34f87cb030a33f44c187f90fca186450187f31cd214bc277839485cf028c008425180e62b840d8c899039501ce5758a2712aa210416c8451113201cc1ed81b100e60f5457641b195e229dc215857d0eba1094128846d091a2b82039c89915d606c40398aec83632bc453b8320819f19bc26b407395d6289c4aa884105b2004c22882e703622b8402c83bb016628c421b8813085a27c44c187f7050203ac1cf83a5139e0b44039849d097a183c06789328363004c173845113e622644aa8aeb144e21042f38975129e10b44f88867140a1fdc140836b04ce06c41e9456f882e12ca020c6970081142620b850881c7038c3d24553930e274c4b780bf0a0a17fa297c89914fe242c0a844bf897e0efc20245258f2219943c783e68a2b0bc44aa894c867309bc19c44f18e3e16d2189caeb10820c4a251c6170c2623ea249c84114ee27840ed85330cd2218a246c4170bdd01ce168892100e503964b180e48843230c460842088e321fc4254467858a09b222ec5cf18e9110e56f87e3123110fe57888a515d610ac53b86690b9223c42cc431395be0c4c29e8398808713dc021826c83bb07744ea442b95d6289c337899907e90c8657887510641106e56f85cf0fc6258c2e384651196185c30988fe87cf105c02b42518bce25d412843af8a7a258c44e8aeb14ee289c4eb887b03ea1dea1aec3c1077610c20fac1f515d5094626b825086b32bc43a2835c8393072457d434391c225dc74e433b9c3e15bc71d89050c723a2c322865112a50ce632181ea864f24f442a41f58cea166c0fa86dc840f091410343258cfe10b2189c53d12c62bac53b8a27053a218c43d82310a290b6643482d885f31dec50542bf95f6090413482088573265478f8f210e1a104c40742b5812e080a157ce2d072a11fc05f86490a0a01146be865b12b219643d9886c8027004c5788a9b0ea222742cb8a7715d50976017858e847f226436241018bd604020e5c9750bce161a0cec29915f9052e4aa8899110a25341e0860f1462201c28340ef8bce03ba07dc74b086d03be39d88010d0503a60c389ec819b1d2c21940a195be2b84499867b01921eda024c26104ba09b201ccae10cf62bec13e804e8027072c1a18e69115202845758a2f191603c4312813500162b8402c89f51eb6117c2288e7f0ae6004c17882eb141a3aa470b82af144e255415a86f314722534716833b15be31d41e083390ed227ec01c8049008e060c6c4810301f613a4085839704fe355c28282911aba157c1ce87a51ad610a44e0851d0a62352441189931aa209ac1be8d6719fa38e46be86550c7225642ac847f0f6617fc4e98f2f0c6902ee20380ba808319bc2d6403787aa24b2009c1cb068622a45758a2f15c2016422f8451144e004c3f1853d0b1a258c43d89b313f200dc23883230a0e2bb4148867504da176c02087610d5616b201bc9630bb60e1a009c1cb0686028415782b50676385c2b98e7f1cd222a45178c8b01e2189409a800b15c201644fa8f5b08a22b7c63a8769030636242748d570abe10a401b84e716b611dc2468ea90672255471689f90092011c0748a2f15c2016456f81cb006e11dc22888a909ce27e41a180a1055e) (ReplayFast.packedGroup 6 0x2bac51389e11c2e35240788625026a35546a88d6d08d2264c1be862b0abe18dc63a86cd19fa19544e489590fb21f941378aeb144e25547168e390c72278429f8ef91e1e2bb47ad8af11a92385c7548e7f0ae61fcc79781ab02ce15647348d5d095e0d1426083ce80f302540748078835738b470b89591c3e1ecc71a86450aa626f20c3c5830b8d06160738338802723ac18a801282cf39fc2b9833a82c30c8c395415b9132235a04cc15b04ad01e604c80790379056e4c181a900ed053e1e0814b861602ac18341418fc627aa05dc417060d02862d783e680e7020430d405d92ea0122025c47f0c9101260a081aa8023004456f89630fc62bac420804b15d6289c420801115be258c29e887b0fc6137c2e7846500ba01241ea8aec8093004456f839b09ce01242e787e308a201cc1898a5b064901ce56f839b09ce27cc2e78a050fc6258c5758a27108214f443d81610d7601cc28e85cd1556106c3e6407395d616540fa823280bb2bc453b8313132e1a5c26987cd03ea294c30b86130ec6110a025cae100b201cc5758a2710822b7c4b1853d10f6114444c805d00960f54576404b95be258c5758a27108214f43f184510776139c37389f3009607740be842c80bb2b7c4b187e30a7a137c5758a2710362104447882b0bb6108c357866f0b12017411b86dd12e6183c11e81ff0a0e2bf453f81f480e72bc444e835d15da1aac1d7404b95be176c0c7404980222b7c4b187e30a7a173c232839b15d6289c420887b09be22744508ba511361084578869703ea139c221822704320a741ed82d11556128c3e6401180222bac5788a77113a0c82023c26b19f900e627b831b048100b641f8aab09860f3a008c07309ce22644aa816715da01cc27388990396322c0788625026a002c570876900b2362475484db16b6138470b8451016a176c2f58c75030613a46ab855f08523cbc00883c70576057c13f8417058a1ab40888cfd0caa354c6b6846913260df40168aeb144e255442082d9139e3d6c78788990ae639fc6c48e171df20f044ff852509661abc337874d121a1f4416d87dd1e42166c4e488cd029d00b616580ff04da043c05d401180e6139c5758899030a072c64580f10c4a04d457087690bb631d40c184e91aae289c4aa884105b217ac4e78f5b016a3c3c57680590ae639fc6c48ea909b62d6c2708e1708a235746b5853113260df400883070dce0b1c1628013005a00e41488675072e166c06a82d5143607640fb85af101228d43cf8aab09b21f0c3e38853075a27bc0ad8047014900e65758841144e01cc27084db09ce255444c81cb15da02d42ed801115c21b9c01c8ae100b23c7c7908409081e02842548a2880732d6c7548d891cfe15cc6458f0f18ea0b642f589cf1eb606146ae8e1701e218943b4818309d204d46ab8d6b0a62264c1be845100b20c1c16382c5002600b45188f2f1c5a3be401c84af009612cc49b89e1110a052c1d6853f06460c742548aab06820cfc02483e5017621643db4167928a13643ff869e829f2564734833a822305f40e181bc814b182c12b404b921a0be2016caeb13423c8419340139ae635d4132850504b60c6c20e40119c2e01cc6c484e71132072c64580f10c4a2b843b485db18ea060c27481351aae35746b5853113260df457581851e5e289c4aa884105b217ac4e78f5b016a3c3c2b98e7f1d522d6c0098451078227fc1c786af0cde1d340db802d0e1a0b5c0258aeb0e1a22640e58c8b01e2189409a8d571ad614c44c9837d0016157c2148e2d1c7218e47878aed0ae639fc75488411df20b1c008832f105a11dc7348401018a286c157859b1ace2a1c37f404b864e1c4c2cd8a0f142a0e543e088030ff207d44f785a505f62bf429f887104d604442de402d830a01cc27385eb113227fc0db874d15d619bc357828903962b841e08e171b12322c07886250ed2176c63a818309d204d46ab8d5d1ad614c44c9837d1e5e289c4aa884105b2273c7ad80b51e1e2bb471685731cfe3aa426d8b5b09c23be4009845105721c4c2cd8251014a012c5758841144e01cc05a83c109ce17ac44c89ff0d5e19bc228801312aa39fc2b981cb191603c4312813505b2273c7ad8ae10ed2176c63a818309d206147978d5d05720944052859b0e2606dc3a682891c2e36246ab8d6b0a62264c1be800b0abe10a47878aed1d52136c5ad84e11df2061c0be80e919fa19542208959005a0cec73484af071217cc1e785af15561e643ca88ff03f21f04401814e809710cc0b3889903962b841db85db016a25545138841084e00b4134810d04ae037c028804b0a7e28cc3b74167873e385c0788625026a002c3b4818309d2355c2af842900b215cc028803319fa14fc32a887b0b6a16b422081670fba25641ce82e7095e12ea1cfc257007212bc1c485f3079e16bc55587ff0f29044608880de872b07dc4ed86c0864f385c0788625026a002c3b4818309d2355c2af84291c5a38e431c8f2f1df22bac228851d150e35246a88d671afa256470f87b3067638d43228e690c92021c022865b0cb20bf4310855b1e4e3c5c06582251d423a2c49e85530ab2195467e817d0c1610cc4c18a18807339a437b8691072900b644c81cb15c20edc1e085db016a3c7c2048427081e09a4086803901be023c4c882db005a24342b7882c84a32bb471684e715d6))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc4ae895515be0d7c02f807d04b9027e5738079013e139c458895f00aa123c237895506be017c0e5807d005e0294570409f92ba2b7a03cc8b109ce01e44a4809f12ea2b82064ca7915d205440ee88410cd2018c06a824f15f9027e4e88adf01922b9c03c8aeb00aa06a41448a7909ce25244a2874510d2135c3468a9b013e21042c282db11bd027e017848f08de11ec5ad885106f2027c2d440c993a22b9c03c856715d62d6c0478aed0896022c4dc409f95da20fc20b86a90d1e05743ff83c8811f1d142c8826f09ce159c305894510ce26e459c805509222d6c5c7869b0502095c017810901b2067c57681390a6e1f9a045c6b9086501d6047807480f317ac2f6874515362bac031ca790cd229a2030c1d709a201e202ac48f16b6015400b801515ce163c3a38aec80ab01540458ae90002123c237847b09ce136c2708b5b013a027c5758a7900c60154045806115d1018e0d9806308c22664458884e80c72b9c3a28ae901920d1c1ba806500c60db445881cb0b0e2b8457683c10b22112c13787df08021a8418380db08a603440798afb000e1b540cd86ce81932b9c1b183490cd62b84458894515da1aa4434844b13a21a3c20086a115be0324068823b049a0aba0d9cae715d60aac04f809d0e8a00040d987450bda11842f589990ce21aa434786de83670954573859d15da0e3422581b304d9095657089750b0e22fc115424d8aaa093412a8afa84771d1413386690ce21b7a0b2c74b086501864e8808715bd01560458ae908f6139c5ad8055010e021456f85db02ca027404f82ab15ce0184570859d04760134136838c84770c1c2258aec82cb005c00a848f16b62b9c2c7874715d901862ed89750b0e176452e86d707d90156045848f08de124427384db09c22d6c11d897d15d2000404e809f05562b9c0308ae102ca01540b1826d0b3a0134183844b15d908ee00b801515ce163c3a38aec84571a6c2f040618bce19aa02acae700ca0184122805504b2098413188b103960d8c1a4873f153608ec05a8461009e1a1c115423b95ce08ec06483b908962bb211dcae70a162bec22386310865062e56f826b007a114a0b2c82304de09ac56f87510d91058e2ed80b515be09ac411881504d9035627e84bb0ee6062c11d84fa815b2844576844b0801022e27382bb08de11ec24884db09c22d6c0458aeb0bd617b44e7408b813a2b9c576844b013e22940e58ae113f21aa4347800112aa1cfc00b89490f7e167422c859104de2bac056835b05b60a94045897c815b2bac53b8ae7071a1aa445282ad02a20adc47388e902ca29a40b1866903ba02b406a8ade854b22943df89550e7e0a942c281250f7a1a6c334829685b729dc47388e9119e29a42a18668858709ac27b8043028613b215dc48f16b6005c00a82b995ce2bb42c787468117255445289490f7e2b9c4ba8ae101160fdc20086a10d1e034401c89cf055f1ffc3ab420788de1244017813f010a081a0d5ca2503550096012888905850a7639e892284cb35446b6853084a30c143128d19131a354c22d89a9031908f634d89aa846f156c3d0423395c61aac33942318a7a289c36e4227874603aa0ffc6b908590496338812483f3132c2c541f795c2322c3b4881c83eb2b9c1848b4d061d077657488a70d1907661d3878283a725d42e041d183a6160457141c38ea2167a0cec2ff033906de63a8adf15c2322c3b486028357255c302418d860a189468c898d0a9213344e48d490996131447a85f882cf1d4c34f404995c22aac2d5804881ab2bb4225838d08020c441838029018a010a03cca9b079223f4347841707ed01ae29d85ca808f075c36940258db6222c161401182e600440128899118d00b651389e0804b00942f585ed15da004417583d515e222940c64025804a004417588a50a2a11441788aed0782179c57080590bda17ac4aa8aeb085629dc4208a270cd21afc230829d10c61b8c236823104f2105c147830902c205543c683fc804b004417480b505d6179c2ed8adf15e20bbc57088990a2a0f0403c89831b12322c078876918ea18940c184e905e2059c0d587c705e22bac51382eb12aa1afc77c8adf15e20ba417789830ae639fc7878aed15c236247ad8c8b01e21da463a8625030613a47548d5d004a006c3b78f2f008d00966a48c8b01e22b8456f876918ea18940c184e91aa235746b38e17026a35546b6846915e236244c9837d0c56157c31b82f115d6289c1758955108222147168e390c72278429f86bf1df215cc73f83c105d20bbc4c18f5b00b23aa4228806b15561e1c3c588f111ce35d40168d7d1e5e256470f87b31c6a191406a8019004200943b783e3055d035656f878102c2261c1848635058a39a41cb83410f6d01ae178895515d6289c4f0853f1082221435f8adf15c21144035828f0212020406a80df0b5e09ac39b855104f106ae00882f105d602d42ed85e719162b8456f876901e231d4312818309d20ba41778af11306362444c851502ce1e4a03ccaed15c20164228815f01fe0b2c13f82bb098202e408480fd00f209b2023cd491aa2359c2b08d7d0046385c0788625026a35546b6846913260df4315855f0c6e38b471c8639055e06ac7348559095e021c32a8047104501ae570805902c20c2420b82c5100e09b41cb80d500d616bc0e181d10e6e11142d8416792aa) (q (ReplayFast.packedGroup 6 0x17c45885eb006a0f044a6886709ae1a5c342406188962bb201ac47b16b600d406380b7080100d605a8a9b0ea22b7c04388b100aa2b8c237847b09222d6c49381730ffe09bc462826d006a000c16585f30b5e0182034c02f01522b7c043809d00aa2b8c05e8347072e01a403380b50a22249a034c4e700aa03543a880a915be027402f88b108f62d6c05680b50352161c2b38068815b02a456f809d005e02f41cb805515c60d1c04380db04de249a033c7510ffe1a7a017c0a915be021c052809d00ca017c4588055091e11bc273885106c6257c57380d5015a2a6c3a884e7091e021c237836312be2b9c428845f11620154571847b16b60f04017828f0212198406182f105de159c04c85ed0bd60a2403380c0818701a40d4809900a6259c1858103101216bc34f81d7126e141c37140ad8b0e25342f582f109ae030c14480ac80d3117c571828900d2019c06682d901b224dc3ff869e81b325142f580c188c21fac2e4402f87822a6c3a88ae708be22c402a8ae3091e11bc23d849116b600bc0d480f305e2163c37181f10be605842d7873701f21d44026830304da030406c40f993f607d41368397082e000c16a880906c103ce57380f301860fca079c3c115ce117c14f8967061609b440483230d3e24dc37140c18182208206ac44b15d902a602a8ae309ce22c435580a8815b051c15982bd029100d61cb805515c600bc1368257006a037c137892681231aac048884504de1f7410440a98bb613740a0875d0ad1029645884e7039502762738ae11162072a032c75100ca139c07c8113022a22c44aa84d70bba25344788a6914ee2baa032c05515c6019434f87fe811f0044573406588c201542158ae280bf0004458805515c611ec2738b5b00be2944032808f15ce117c5718aeb144e16e404e80ad0d562bac5358a7115c6000405287d90f820ed42c340a58f961184342408f8d3e17ac2308697052e1a1a032c017002a123c5ad8ae70b1e1d1c576405f80aa2b8c02f8017002a123c5ad82b880bf117c27c8a2715d50156575805f00aa123c237849109ce019406a80a5015203cc56f826b010e208c4148ae705e2182c0d48099102a09b404780c281e7207c57040c393f2214406180b70d41034618a82408157022441140a989ce0494248846f00aa017c273806515ce03540548281019231cc576844b05e206043678e1708763be47878ba3117e10c41e085db014a39ac4348867084a3cbc7168d490c56362475484db09c2072c64580f10c4a04d46aa855f085202ac03280a90bb621a4433842501121eea055c97d01a2095c02983eb060e03cc73f80ab0026267441180390346357467f85e50d920f2c4438d5104ca1fa42fb87f31ace264c6508d7d06fa0bb44ac8e390ab218e43d985ff08fe24143d6855d1d1639cc3288e87008a3a8c32d822501963c5c793855b094e0bf423585391e463c4c78088e11d3a3a7c24484490c11049640f8ae081e709bc36440d180be12445ad802f040e22e4131868f0ffe2a6c3ce40c9810e20a404f40a980ca21a44338425047902964348867084a229453b8841014a161c05480e700f22b7c06488a501e5032626b80d101120b6c44b40a9914a21a443380a50b0e210453b8425019204945738087105202a440f8ae0824b03cc56f40c995ce219c43484d705120494434886715ce029421284d7051229dc452866914d2161c06485b707ea2b8450e8873144602a412581630fb60ed20b1c7cf073208d40fd8212824b2b7c05480c915c103ce2c1852711d2225a06ac4e700ca21a4433842517462ba428188a514ee210425d80a50b0e03542738ae900aa017c032886915ce12442378503011220a4054881f15c1035656f85830cd2239c53440d181ce06bc43540c9884a08aa054c09f0502273a052c5eb139d019627380c900be139c458866715be0154247846f08f612445ad80d10152017c273866715be021c13580b50bce2b8440a849108de20a44e5805508f62d6c03288e502c602dc573809f0be602542d787ff014902a604385e715c217ac05a85ed10522b9c04f807702c61d444e788510152030441080d881a31244237805f09ce22c43338adf04d6021c41189cb091e251442b862d00ca035440f8ae081932ba425885ed0bd6273a052c82107a1023e2258aec80f309ac2df405f95ce01542738079103e2b8402f8aeb0d1e22c43a28a79153629a44cb808f0e8a2bb434788b10ffe0574424875700c5023e04f8281104e08ea02fc0a515d22d6c273805f103e2b84458807908be1d1402a848f08de11ec24880c90302027c017813901062bac0738a7915da1c2c225808f016a16443f087d70b0e25b44b987ef042216dc50e816514aa159c1a4837901a1023e23d8b5b09ce015403c88b1103e2b840528ae90192060404f8aeb0d52105c576844b005e020c084828913a220644af846d08c2023c2b3843281b317cc0f885af0ffe0f2206ac39700aa00bc13681a90e39034636d819c81931d141408a9b104e018c57540a5814a17ac2f688b10e8a2a6c0318aea814b139c23d805f16b61d142c887d70fc222c4576844b14fa117c4aa87bf0b0e13544b6897315d6032416d88df054a1614092868f00c619a434583ff1422105204fc58f014901e64e88ade80bf01e4068807915ce017c04f40d192aa2ba202fc95f091e) (ReplayFast.packedGroup 6 0x39ac30682ae831f2b7c29e818e83f7348c69281fb0e621dba1bac8bb15e10db62578165005e0f542524361922238b42ae435f810e208a1aec3bf08aa10121acc5ff06af07ec241896a86ab2bb4163866486933c3c74586511d4601141128383019623843658e9d0e1a164a171c2e30b690cfe577817d05110c5e2ed88da862702d43e4430b95e222741ac42e587aa0b9217bc0151c2e0df216bc31701a100f601e80e08333066413442c19a2216041a341f384ca264a0bcc5fd0a8505d644c88b515d212bc0b2416f89ce25220b2c49f16b60f3a052c0a50ab104a60b28148806b00d474940b187be05e200ac6391c5a38e2006ccff15c600345708c8901e217941ee833f0c7620140588d4903ca35446c48d5d1ace25642458d7d0a920b5c2b08d1107b206b463a85cf15de05f400a801d02ea0d2208ec68708e102c60068c8901e2179419f8ae119fe02c40068ae10ea6179c2f086fb062502c66888549023a133463a8d250b9e02c44ba824e81632b843a986e10a2500360068aec802b2b8c1358505007a07ca007c00f052e02c400a898281632bbc22882c0802f0c142a4400d801a33fc3a980170ea6176c318401795be31d43b483050bca0cfc0d686b90bc2322a009ca0d0ec100360f481ed001a2b9c2c78aee801b2b9c00680f1191607b40f48ae305ee095c0008aef0ec2139c0b7400d99fe2b8c2f2833f002634442a48017191619b409480b1001a2b9a058c0b115cd04a62f2833f19fe004c6888549099a1c040fd8349002e322c336876906ae1f7c3ff87531306000402885d3047901463a987ce802f2b9c0288975002d014657782e905de260a00bc5e70ffe1d4c57784c709ce187436b885d0b0d004e5778013002e0ba4573401793060bbc573400f801e005c4c1401399fe179419f8ae3038e13340098adf18ea21bc1aa8adf00a2260c0008aef0252139c0b7c5e70ea608ac0e5816f0f75004e2f281e50ffe35741aa8ae315de11340098aef06160bbc573430b95de260c1748ae6802704a421984e109b610ec6c4835b12b235246a88d671afa23ac5738059076e004c185435b8bb6263a117caab045d0036007800d0b1e2bba1aacaed07aa2bba1a4cd4903ca35446c48d5d1ace25644b58d7c83e72b8c6b9881103e619da1a3cd1913190d166c48992867f07946c48964859b039c0d082cc867702242d34327908e20c42e443259ad63602191c4a112d50b4e570880d05a50c866918d250e5a1ccc57e42bd89060af218ec51d11da0d7a18dcae7058e1162117c68f045e212a17fc2ff15c5017657088010b56017218acaef05d6131a189c975049d0c3e11189ca861320042d581d685cb2bc4260823a85570b9457842a985560aa20d7c1af15c508c633a82308607251c5d48944806b00d474a41cd839a2bea17fc53d0b590be65558a9b0b990bb642c8407081a19ea173c02f05110b8e5c685b285c339cc14d898685bb1ffc46941778f3a05dc3ca42db95c614f43a442a381ea135c15142d58256047c57187250a76145a160caef0b1e10b215ec70f1126074215dc5930006052215ccaab153608ea15bc68f04250ace57782eb0ec1030e7398e8d0ca2011432d80c30c0d0abe2bf8e9e855b139c1758274854b021c10284f5095e1662151c6b10d290a7e5788989093d0a5e57782ef10250a26577844d07aa10d213ac32b044d09a613f80590379029618280a4835b19541768ae2831306b40c4879684c70f54576426185c2348c09a82c919fe33f459d8d2483f32b7c01f82dc81c7038c574405f80be2b9a0c6c1f903190976574896306a90946331825080d3198c034425b8aa62b9a12ac2eb0a2900de01b8af0849f2804570424d875609d2125c43915e109061f88ae882a30544574423b95e211cc24c423595e216845d5857c80fb0cc403e4075815e01d2109c9db0f3902ee1e080ba83c7078c4df421185de182a103c89f122505260a48e9283f7007400c81d083eb008c00f81d081af00fc06b41f193822ba20f5c31100520c1a0e1caef085a2ce421b41b38ea61474528849a835f1f8c079419d81d212e20cdc1c315e105961488592814b2364052416395ce05f41788451085905865768401166e0ff20a4ce9509120a8a0a3cae10a9e178c28c414182fa2b8a066c0cd15d904963e68b930f9103e657187e30d5614aa079cae30d56154206ccaf111620c845d7880a81ab0b8c12b407d80fa07c2066c2c50cc90216042897c818f3a3432880450cb6196417e86210ab6030e7938f1701960894060c9b51d4502de28e84af0b4102b62e78738815326342c085e4814b34445718cfd0b02261204ec58f098d015647f850911f900d648a891d15f900be3a8805515c61aac413802f020e044c42d87fe805f027402a8ae302e6249c2378491006a039c017866915d5027657489cf15d502462b98e6a80d309444ac406795d225545758a77144e054441b849280cb20440e8406184d2096c104403584de18a4102402f806a2b7c043803515be00bc02a8ae308de12440b981eb124d017e350830b009a014c13682c104ad00d6458805515c6139c2ed84dd006a1d742b4403580aa2b8c3f186c8805f0154571846f092200d4573802e806b249c3148090805f0154571806709ce019424780a915be021c237806906be257c02a8ae300c21d4401780a5013a))) (q (ReplayFast.packedGroup 6 0x84a061c0c3150e210444c89550d8a076c0a988df04f21dcc3b240079e3e0a4c176827d0382001c09387ab056d04ce09985a30d210d262f388010d3d0a1625e828506b90b9e4aa80c08527234421a8293084d0b7e5718172857b2a6c03142b9953622c403142b5952214b214bc975049d031e7398e7f018d0a360908128849f2b842f3824e851335742ba83e482b30e6c4db400f82b2003a126c69b07f5089e15e85fe83f310f412641d1943a0fca0a6c70f090605320e2c42107b1069e6508653193d04c66ba87b51ae5008e01180210865048608f81210d2103be09781310d21006e00c801b086502fe5768af10b2e19f455580b8801f0364576800f15de03bc57380bf141a131a0a6c6e903a1003e0a68adf017e2b9c5708aef02fa0844007414d95c61f7433c8a2708f9003e577800f07c2260a046c95b011904ce72184ef004a04ca09bc2251eb6250a099ca910f35049e226817d037902fe5768aef017e049c571801115cd049e0be81a3029a0f540b1895510822b9c008813713c204cc0fc8547051a0b7c060c89906f102fe05f8ae30cf21f74513847c817f2bbc56f817d03462ba405f82b507aa058c5738211026e20d406081a705c903060938ae9017e0f545738adf056a08440e280c0824f049c06041a78df617c20d2c20b02e633fa0d1c74b051102fe77c80bf024e2ba41ea8ae7052e0302093c73b14f2191a060c0b10c3102fe573817d07aa1134574814d15be02fc1728355103e0b9c1138ae0817f2ba40e283d515d208ec25e84b71cfe3d6c5738e170572113439d814d1d522b7c797833f038610ec21e82e901822b8433d80bf19fe021c0d281a70346049c06f42278272122a0e2c3d505721cec4cb899908c207143ff87ce838b26644cb84610e76089c4138668824f102c0d440bf95be09ac05f40c18e761c0c42540bf98ea0d9c1cf85751aba18bc10583a7074a18dc56f81271e1e38b45738e6b15c2322c21b867b06e636241be887908fe108c70f83491c6a3a1c73989870c2a02fc2a281c50ede09f400387b90181089e2d487bb0ed61e6a0a6caef044e0534571801115cd05361598ae6826f053409b422795d22b7c5738aef06560c5411380ef15c1089e1758226891b26c422e440d86c239ca0cccd19081903067168ae71cd6387c2118e351d160304328897e82b31cec38487df0df61f4209cc159033204e2245c07d013d12063a28af088fb2b8c377882e85572bc41ea84e705551116175844488f7261c1ec44778bbe117a211ce1f084507367498e9502520ddc1b781cc88e725ec4d8446f852210ca211c3cb0845030e73580c288d711ac797853888d3257c1d1894c815b02b44028c750c4e33fc1054465913a29a2060cea101821224170445f8f620f6a22ec2490955116e6a4841a855f0abc4704459897a12dc57d406b95c6289c2a8872500d609e222bc5e7125d1156043875a8893008400f801904de1f743f1804315bd111e1d28d4904c91116577845103850f2670f83c8836f3624571858119fa06dc0b94443928a1106178876115cd08ce57187dd04650e0e7108528826f04dc44042af87060aba21fcaed07f22d641fe42b595c225d42f388010c65026e04d82b488730e6c4488117078510de6c48992886b3c7c50b8f2088671e04573443188420f3a215c20b058233fa212c581139a2242042c24501090f8e68883e2857b0af4448442387b610867168e34820b1c9438c409595c2025402c8397015e0412182c95d0ba1082e182898d1202195c00b40c79df23a2c328804515d63c3c74380c1018e089478f8f210e1a082c207c78d081d107644889b6883726c425583c7082b09241f8440f91c20aec74e440d931a1e14078440991221e141cd43d787ae0b1c354416195da112c0b044078fc61322202c4d703250c7e1c483f4807300e418f84f681a3264c17b403981a200e214cc2991236245c13c43ff83ea203a1fbc6b7125d0fd626081e506d90fce420895511090fc66ae889087d71ffc3ca4111889a04421f3c7510f910f966b389e881e303c44c689010cae27321f1c3ad1a3224041608cff13990f761ee8ae887bf0dcc4bd858119fd0f764208a870a4616320f9c62b03e50ebe1cf83a70abe0e941d74183875a060a1edce5112090f66728893c879f3944322401588fa00521e5c47d1c750df61be801487930df471d43299afe0ca21e3cd7f12b109861308d54877f09846ab400b84c2002a09ac1351aa90e9e09a8d56873f04d400541ad835a155a1cdc1ad0ab10dce0d68d52860b0c141ee4367860a1892078c0f107b90c9e3a58373086d0946193826682eb05d4578409d813a2bba0c6c25103190b9e1738aee863b29dc18e408d950a0232151c0f705450b3e1b38af082cb059457840a99b120c14312813515c2322c1cd876901520e7c167873b13260e9c0d6882519fd0ee6484884709650ede42e81ca8767117464541f38abe07ca1d7c993059d07ce0f982ce875b03c431243a79aae354c46a43a59aba15d4192439f8016355c2af439b95c2322c3b4818285c70b8c5714141802205021ccc4cb13c5064e4ae85db060506460c9819101bd029e05385c2872b021c25781e983d220a201ec07904d6050c136839700790e3e1d983b512990e3604d84ec84bf097c3ce43838c1a17121bcc97512990b961728af0855f) (q (ReplayFast.packedGroup 6 0x217c7878f1f103a02946b380931cd603940ac8e1f06e636240e280908127385c42f847f034e03cc09b8093136d05b6458844282d3004467f41458ffe2b7c2ed895d080e1aac26c856b028902460798091026d05163ff8adf0bb6257429e8a27080e1f8c0c780cf09b221fc10f814504f103ce70b8423039e04da067c71b046101065778aeb019e139c5718a2715be14f44ae85db041e1f8c0c783cd01f203cc13c883d008205b42c8404195c61f8c4ae8a270a7a010451b414d90220532067cadf15c61f8c57782d715d625742ed882b031e033c5748aed095e0f5414f823b116a2aac4ae8ae30fc6289c29e81af01f2106420182790cde087c23184d702d223f2067cadf15c61f8c0728ae3144e2b7c29e8187019e10620e2ce1706ee071216bc75115be2b8c3f185db0b2107d667e8ae31c2e1af449581f50e1e203a12dcd4919fa35741cd8ae306b2180a096c26710fe1a1c10941179c5a385c16b8e1f1c6a322c6a48c7304b604b408b839a825b3524639820b1aa2359c70b8ae715be0ddc4c3839b01de04b205fcd4919fa082c6a88ae3017e0d3425588111a92106c255814d8df20532146c01b05190dde71683c70e22096a16bcd49191603c46a88d6715c231cc16b84ab078e001428284a107350b5e0788d5118e62b7c6b384ab078e04c416b436f826a06b2185c05b0e310c063ff8193080a136418542e19a920d9c09a82a304ca35746a88d6715c6344467f8017060238b442f82b71c3e38d41b781c4834f11dc17089a4823338b40ac8d5d19fe2b8c6458ae115ce3524639811906ee069c73a438f8ea6079442543779c3e0dda0c3cadf0baa061a1bbce2d1c6a0dda096c29b025a14d20d3cd11034d0de64d2845f0046006c28284aa86ef35246398adf130e096c07780a50a6a045c23742b79a920a8c6a88d1115c633fc00b82b686df096c1b7898686e71ebc21842e19a92008c00d80ef0a0a25a420e41a79256008c00d80ef12d2141435e8ca1193e045c326829a82b335246458ae31aba34446398cff002e0dcc57082a31aa2359c56f89b702b21be40d382e085e723dc13c41599a9233fc5718d1118e6005c17982a31aa2359c4db881102b10dce448877705e50c8e6a48c73054635446b38367026a099456f89e906520c8c052436f804603bc4d74369804603bc4b4435d93d21054194435599162b8420d82b91942327c08b864d07850d2e355877c867f19a42324323834e0c8a12ec39d04b90c5e355831686171ad444142f398e62b7c1798890860327a4408830082b3352463982a31aa2359c56f830b025a04bc37c8158861735241518d511ace344400b83c308720c2a0acc53502b10c2e0c68323136d0c064f483290df20f0c44842f38dda0e6c21c812f0a690b866a48d11136e23e40c641f99e0607e215cc2b7057212343bb80be85bf197c78742d78a6a0e6a15cc45d056f35746b384ab13be106a151c36708550a5e5708c8b0ed202fa13ec2970415073e749848904f907260a481cf039109d63048274800f001c57542978f0a0d1a0e6c16305f907260e6800303910a4e73f828583a23a1c02281db05090a26743812112e10096078878500490a1632d822512a109f62118e1f03a238d4022865b02fa0d2c0b1855b1e4e1a6411286d903823a54743891f05c104de32486d9008a04da0f7cf0103dd07267498e9502920ddc1b781c884eb3a7417942378c223c9211ac3690cb907e61b48f188197032c32e41ef81963c620edce8d1d450746745864e83833a2c75141bf873e18ba005c00b0c5d06b61cf855e834b002c2af41a39eb219620cecf590c45060e7ac862082fb3d6c32c41759eb6188a0b1cf5b0c41054e04485428283228c5734139833a2bba099c44515dd049e22a8ae880730b5c01c40cd916205d2063c4db03f1030e1eb8aec817f02540d640a98bda0a8a04ac20b06e5024e09882ba800f001c577402583062632007c47f0c95001e003800f09ce0362007caed000e2b9c007814105d612e45788a9b0615003e0038ae915ce0094570800f052d0096175827501b1001e577800680130fdc1db4007800e179c0e588af116615ea003c2df15ce001c004800715c209fc573805905be2bb40af844d15e21d1453c88b1046a02fc2eb899902221184049859d01f90026576844d02be05f45708269037e09fc02c821107aa19940668355022202540f78093013e03f409c83010d9d001e39d80070bce072c45788b30499001e3ff873b0d8602347548ae119161da41d681270bda17ac2ed8d89104a31d467f80a9034a0dcc1d388d5051221e400a82b91eb6001c37a86b50dfa084c42e84d700123cbc3d187a9004a04cc70b8e1f079610c471680c303a20e3a061cd8915c21da46458c75034a33fc1b988791c3e38d44c383ad074e23541448e6b0846031a003c1270e761ffc3e885ed0bd60ae47ad800700121c143b68212800f322c1d682df024e176c63a81a5074e2b843b4873b104a33fc1b988d50512362443c80d915ce385c70f83cb1c5a38d40468aed0d8601643498133130e0714054801508623cbc3ff87d110763c3c75480c309c2136c00380c71df23aa42b9864b1e1e011432d82371e4e3c5c065822513763a82063ce6b018d030e797805907aa05f40d1828502c60cfc21e8ef9000e030a093c73b0ffe16443e486f50eda) (ReplayFast.packedGroup 6 0xe944c985df1df23c3c23b82f302fe011410f4063831e26941c1823102fe02441aa403995de2bb4573817300722b8a004caef00c602b400489550e821d0c26b8ae10bce056a004c0ad0e82018c57085e7022e139c0044117815a1d14574875305ca2bb2056c06315ce2b8440285e70d462b8c1fb86d7076e00e4576406987c602b4645406395d639fc003836f15d22264120884103e224243948d1107ba31d40d281bb054607742b989551cd20da43b48d8915ce0dcc35a86ab09ae33fc576801702a6264c1b2803905ce018c71682f71916012c03484771c2e15cc36c8ea9044a0dfc6458e2d1e1e1da40038d111b123be408b437386de1ffc574889912aa1a9c3b387790fa10dbe57383690422083c576435b92f20d6a1b4cae302e50d867168476865b1394196435b9c2e053a18fc6d9044a1a640d3816305fa05d432d80450f6205fa16fc4e1089e12fa144cd110511018e44c844b07aa1d1401781c3088609542f688e700c506be0ba8707035d073677c81cc835f06bc18f41178db2089434c830b05be1c440be811700d10d661398e7f1d0d0cb632d827306590d5e2068323938e08941bf8ef9061507ee36c82251aba0c2c34c838305be15940be811783f60c8a077cd5d12e2103401180ef022d0d560228225069f196c196c69902fa0c8a0c0c18108d60bf2191c1a7063f058c17e430b8db2089434c81cd0cbe3a1c0be897105fa006c09081630ede069a10fce7f1df22bac0488e87044a073610f86991e3e0b7c0e641619c2e08c20abcae10bce017206ec41101a72bb4385816102ae119a041c083070a037413780d2811302242fd80d685132b8c67e8424838339a421187111cd22ba436c81c1051213ca182cae30a761c7c36882da8603273412642db85b62b8a15ac3c3056a0c82058c2a31a22207405842f39aba385c118897107fe1592058c0b10eee16ea16dc53b09e108fe5438955108208fa16bc95510ce20cc3d242d387c634445718cfd0b0227342dd42c78ae6271a15cc2c7013d089e01180ef0476089a14fc971052708ec2ff4285836a3be438342379df208da13ec4ab06ae093212ec699034d06960d281bb83760efa0ccc199077d0936239845d07e20f1a11dc023003614120edc6d9012215cc0ed411982322b82118c383081905662b98158843f1a6432f817d05fa058c0d381b51e421c342078706841f078418f41cd834e05d40e641db9cd625c20e8c32d087d073e38381b4835f3c8c0d7417f9cfe05fa0e3c47306b907166a4813b017d06360c683991c420d3a0ddc36704fa0a8a0ccc3e3075a06620dacf29076106be7948562833b3c9c0ce41759e4e05d20d3cf270761068e7818f12831f38841e5417d9e5e05f20c3cf2f03450606797861e82ff0f3c0e8416d88fe07420acc3cf0c95025604a88d482a725ec46a414f86c20f620a2c3611ce905064c38e7481af035c56f413f901206ec185413b82760ae2028c13b00a1029620480a4827700941ef413794d62a34534411b85e62ba2067cae915c603e43f186ab019e097208cc54f05a5045e4b48564804b009415140378ff62bf2006cadf0bb600343ef80370ea61642028c45b038e02fa006caed006e2b7c575811901b21ffc5778ae71c5a385c3a985db080e003470f8c7306ce352409a8cff041609941a283cb06de3624214837d086235746a88d6715c63cbc4ae80130922139c0288887104e220c754830100be1fa435a88b31cd63be41db89491e1e0de408b87f31ce639fc142401380262bba08ccaeb006e079406c411195e204442cf403795d600dc06c4111975e165a079cae914ee15da060c36704160e9c04a88d51326108c4d2836900d102c604a8d66806f00dc573409d8b461e9c3cd409395de00e627382b2806f00e401b8adf0bb62b7c4ae830310d2219c42640858ffe0d6a01ccaeb006e2b7c01c8aef09ce0acc576403995c61fb416d403795ce00dc57784e715be00e402fc2070601010643f824c80732ba42578e6b18e60d9c6a4836f1c2e00dc5778d8908522b7c27385db1d52138426d802f1e5e04d40208aeb032638b417884d910d2219c443803915da2b7c01b8aef09ce064c17880411df21144433886909b22ba425785db005e3cbc73f805f076e072c1e981b5116a03341fa8aab08e1017e5708059062e33fc04983f502be021413f88b50222053c2c340399a220a8c0a287ff05ba0c042c88d5104ca33fc34e86b5050216a445987bb02a61fa44c98017076e161c2fb897d104608143f9837d06aa2b8464583c119423be409f847f1c3e108c71a80b10492021401c81411cfe017c739809d050902c670b81191e1e0a4a04ec44b1e19024e7358c7306ce35241b78e171b1210a409a820b04ca264c1be847f15be38b442f8d510bb6064c26c88871d522bac6ae8d67022e0de473983010b2222cc3f48f0f0b0e1fcc1424091936a076a01bcaed006e01041598ae6806f010456f895d15da00dc0488ae908820302048c95d0bb605b4257829f116a1104182403795da2b7c2ed895d008200dc5748899088500de5778aed00822b7c4ae85db02da00dc1ea8f2f19162b847548e1715d631cc1b38d4906de04d425782e504760a7c73f8d5d097a0cbc1988ae71c5a06043b0809d1df210bc17880b102fe04ec21d843d1a220a8c19183e902363544132836506fa)))) (q (q (ReplayFast.packedGroup 6 0x11a413b894881c70a2c56f40c98d56091c064899708c20372064c75114ee2a6c232408981122bb2056c33503c5020e3308109048a0cf415880828147112446e40898112207c0068ae7001202b457483f50662028c57084af03ca112c26083d501922b8c570806f0ea200240f286ab0ffe01c418989cb043a085c11080b90a9502b60568ae301c617ac2f689cf15d5038e35580dd8ea21ffc3e440ad801a00240f0889d03ca2b9c26083d504d6025c12a82ef118e163c1e08929041e02d42f385eb0bda15b41658ae115d6143c53b80f30cd211d448780ad0cc20372004c009001902260068133005a2b8c35587ff07cd01660858ae0806709fc576815f089a0034003858f00b2030c0748257013e06f40198ae30e4600fc3558a270b960614171406795c61f8c17f405d95c20c2402e402d95ce38b477c8aeb011235740168171127e250449d813319fa0b2457185e70bda176c3e187c700ce1d443a6887f15c2322c4f28c751b123524578876901e2029414b8135055a02fc22381f306522ba473485df002a20e400884771a2206dc4bc816102b20b1c73f83b90ae63a1c7878111082e1724259832d121a038c790411195d6179c5708ae7011200b43a88af1055a2ba40998ae31df20bac3e383bb002239a471680671916176c63a8d890ed202fc68881b702c2352467e8297059204d407884471aba2794052832903e6005423b85df12f205641638aed1e1e39fc7438a2708961f0c0f5811105aa1dba088cae90ae60cb2071c99f134606e2044c5e702662b8c5738ae101120ab45748aeb005a1f1c3e189411262044408a883915da0f5451385410aa2038a088c02d0bda21fa044c02d15e21d42033c009090100b60338aab127e250449880b502662b8c54d8aa315e22bb427383d5014e0b44574839307020ccc19a86ab15d6289c01683f30d7e04e43c980710ffe1f643f28089073a0bec11c8860814f12bc195875e812b1c440c4406780ce24fc0888aea80cf24fc4a08931127604cc57184e70bce2b8457382eb055a2ba40088aed07aa112c07d8ae90ae6385c67e85e70bb627945718c7519160b240048d49026a2b843b48095052e045c6c480bf079239a4716871107b634440db8231058e06b4214801502b217ac73f8e8704e60dfc0338f0f15d62ba442083f30d7e15e401c80a6837f29dc19f410b821607f2042c98b0cbe02120ddcae91cd215cc13a41b5872e036c038410d821a11620d7c5db0bfa1642099c13301b22baa0d2c7ff0d0228b448181e703be1c5c193859a801734444e6813b001504ce57384e705662bb2021caeb01b2139c131813315cd006600c801f0042010a053c39d014e09e20d1cae119161da401240bd8c8202f418e4127817a049a0c4cd490311066e5748a2705ad0656149847a831f108c4d2823b136d047608a811c81e72274079418992e2089c0b0418195c216ac0c08147083d060657085ab028e11c20b9cae90fc619d438d86dd108218042fd84fc82b7062444c85a30329054e34087b50f39049617680da81572ba414d8433121a1bdc2e1851d015502de2398116813716bc2d184e3102d022604488750a0101e611783fc80df01bc57787511536209c03c8751104e1ffc34f85eb0cd22baa03ccae315d619a403c828115da003400483950b1e1d8454d875100de2bbc017882715d601e633488bf022101c6137826b024901be0068071010e2a6c3a880b7104e056c35586b515c609ac0a18079013601bc1f681530b3d056e3a8882700e2021c54d80b70ffe1f441378823013601bc0a9819b07da1a1c49280e704060ce412f40718ea22a6c00482cf104e168445e88bf07da1dfc34d829c80df01c4037820282a71254242870a800f001c006414d8136050c1fc8071040505060788d110b020c02092c79315c5019609a8265064a01941a340e1821e0ea407041179a9227a40a6835c820335241d6813507c609946888ae319fa16044e681c681df06fc0d685751a9204d2060c0111a2102c63f28792815b2bac2db833b09d5025e577802f0ec1023604b838c810b068c0da8237030101a60438271096a0822031c699035d00e65758ef90e1a0d3a005c71101dd0026575808d000e344400485751aba002c6c4817315c602b470b84290d6e1ad442e8f0f00723aa43618cff0ffe1cec0428069076e31d41df8ae119160e943b480b1132612ac1be83c902a6018c7358955020208fc26b8e2d0d222534388897312da11ec0bf81171df2159402281250282087a031cef9000e02b435b80390d6a0edc6458d89001234440b9873b00d20efc1d2899315c62b9c70b8575010a31d457087691aba02c425583c919fe03040a9800b08520df47878ea902b63a4c74a8489123e260414d806282b7003c0228e7f03f5018e1e1856500c5054e35b86b510ba1cec54d82bd0bd616a43dd85910ed61e6a092ce171255045e38082b50642008454887a915020a645098968815b00243ff81250bd61cec41387d1015a22bc3b6812c815b00242ba8d89000e1f4c63a845715c21da46ae8c8b016212ac68881bb074a264c71685df0e76209c3ff81250bd62bac15e817319fe0b2415183af002a2b9c3e887e10fae3c3c01c8ea90d86385c38880ad1cd625542b9823f0d2211ec08b8ef915d61fcc73f831e822f2534433876d025902b670b87110376) (q (ReplayFast.packedGroup 6 0x226457180fb00c6362467e8d49028200a42b98e691cfe066422389931aba0eb40778365002a012c14485050bfe0d8436c86911e1e39a42b98e7f1c2e08c47168e87125609cc0dd837f1316264409b405984ce14cc43d405595c2000c0268059073a09e42d7821b017623f2014c5731cd239fc6c48199088e264c6ae83ad01de0d9400a804b1a9233f44e68ae30b02226478787ff051e04bc37c890d0b46201c47f8055082e02ec71680291c2e06f40e0826d1d0e09cc1bf805d15d610fc347815a80db2b9c22583d505d6139c00681ff0ffe00b43e440578ae639a46c48cfd15c60504688819907c6111c4c98d5d051217fc1b086d9075a03bc1b28015009616040c689711d0e09cc1bf8e1700ae38b40dd82a70109018e39d8305013a121a02ecae30b0233f46c4841315d63be479080e10cb631d403183710375015e70b8e2d125501262738ae705d6112c1ea81c2808f2b9c02384e7009201743a7802f027204742d582eb08960f540ff80430ffe074c4ba890d1212015c20b806d09ce2b9c175844b07aa070a036cae30e4a0e2c4aa83110e421a0426b85070429017622583d505d6139c07d404995ce0bac22584e707aa07fc2f04047808e04742d58ae705d6112c27383d503fe009c021802f001a1d3c0d98aeb009203ac44c81d909ae210407d81a50f49012602185ab15ce0bac273897500ae047422583d503fe00bc0a38181072208040d28156808f2b9c17584e708960f540ff85e0804f010c57387ff09ce055457085ab12ea051c28d854d004e04741c880470ea6035c576404395d2009c5738ae902aa2b8408e84e70b560cac00689750a3615340a383a3095e021c1b18aed01ae1d4c18484d110ba23fa017cae709ce00bc573801100862b8a017cae902aa2b842d589750a361c0c013838f01ae2bb2013c4e7050e029a010cd491aba1b1c67e87ff1b1209f40b1817b080e31d200ec1e9013d0016006813315c605ac0478021001a05ac0998ae30d562bb41ea801d12ea00141278ae700b60bac162814b05420e2c06280790ea600bc0244005803a25d457683d5004200340b58899005a139c00281e500fe02bc056805d04f60e2c21680270295007657683d500422b8400281e5003a02ba002c021000a016c57382eb0776052a002caed07aa0084006816b005a139c0028aed07aa008455580b909ce02c41c9838b01520f54036842c81530e842168027029500163ff813315c61aac00280a90e9a1a1c0bb8104815304cc57186ab015203d408982dc815304cc57180a904ce2b9c17582c507760c444aa80fb09ae20cc18c888480a708e4371402195ce112c576401d89820f5406484ad001a2b9c010801d077a02cc1dd805301a60bb407f41bd9a92093404a412b895e0d7a035c12b15c60b6c035826f0ff906e61018b41041900660f28018801f108c00741b79322109c040825912f906ae011801b058506862b9800e833b34440db418983ca2264066830f15d1061e63a84cf1915044636c822506f63be408841858e2225c474388e306f6262c32f8ef9039e03ca0c1c0f31302069a09bc65b026d05f67358e7f02d905ee00b83b31399058e67e8ae30416005c0b141798bea05e20bac80f05760d0a096c7ff025900f65748395071200f412b4171878221742c3402b9106266c015416b95d2021c257832b074601ba0aec017040e31d208dcd890955038607c811a815f2bb4070807f95da13040ae80b8806f1bc40d580370f9901d657382e9063500f60f68075015e01fc257806f0079059612e80f282c71b1c13e4137834e03ca071c13701c60672079c13701e6061a0adc15b15d1054e0fa8ae6817b02f456f411d81ee0472028c05102a502b6056800c82b30a0c16f4155855a003205bcd49016d034613281f301a101e603c840082a7344440e81c4826f04dc17e4139866e0dd209bc183005e058a031c02f00c5049e01781cc807300bc01c4117805e0c8a08ac02f06ad0446017830a821f00bc10f410d805e0cb2085c02f063d03ce017817c81c700bc0ba40e1805e0aaa06ec02f05c9036e017816481af00bc12540c9805e1dd2058c02f05a1028601785cc80bb00bc1e2404995e22b8c0088ae109ce25d42d5814709322aac575836b100200b444c8aed078a012402e81a5107221fa017c02f15dd025e73f857312c1023641189e681132b8457383bb060e0284081406f824e0d8a030c2110352027c4c1817a800f2bb40038155011a214a017caeb001a02243ff875101622b8c54d802f001204cc038861d15da0f5419d8ae7089603240638395095e01bc04b82f105de0ba42c78a0d0712272c2528153097a22c40c98157013206a42f980bd102a16bc13683d10f360b14347806103a1025e04b8ae681931d4454d80c905e2025a064cae90a0612c40b581be817b043c4e140b181c6032457482471536002445880870ea21ffc355828b01620d243e880dd00e2187457087d9016a1184016899714d202f404487511162265c09b80b515da0f540438929126e0ed45738295143e11b441a841711e621f41e8803f0e2a1a3c1a880e10756043435440bd81e6036c05e8ae9010e0a2c12388b1005a03cc22980b501ae1d4423085eb0d561ffc07381a1132e22c404482471536289c43382db126a09443728278817b0a9424b80bd072e01bc57340f392be) (ReplayFast.packedGroup 6 0x39ac5718317010e12bc0f28aeb144e1aac0ce800712e218540768023003613dc57389cb00d205641378521057e154405a8aed096e203c09e8032800f2bb400180091a9233f41648135035a385c64580f104ca18dc577800d006e01f46c4899306fa00ac735842302fa39fc25781e515d63aa426083d506da0374226815f065e138426d80e915ce09a478780070392045a023caed15ce000c5778009006e39fc70b802b1cd608c474381e5098203346a48cfd059204d40d68c8b01e2099431b800d1b12264c1be842302fa12bc57186ab009602d42c380a30a420f0402389cb009a085c029404b80062bbc0048e7f1d0e3aa41bd800d15c60c5c0f284c106da12bc5758a271c2e020c023801b12560abc0254053844203f2025c0431e1d011e006808703ca2bac5718a270d5626440238e931d2a0524094891f048601aa023c0031d520dec471823501e6069c77c81ee8057000c0048aef001a00dc04384af03ca011c5758ae3144e1aac44c8ae702b2012c26b866f00ce00ac4338aeb144e255442082d9126e0b72015c587016a2bb426083d506da03741a0808309b61ffc26c807100560494069404b95c6000c5778ae7002238b45758a2712aa22642b98e170012352467e82c9026a322c07882651b12264c1e481ad0c6e0df400680e50d7e0c0c4a6819d016a0f041ad82cb0ede000c73f8ea91e1e3be4085403799160924574803715c6160467e80f1001235245778ae7002234444e68473023500de0048d4919fa0b2409a81ad1c2e322c07882650c6e2b8c5748aef15ce0044080837d1c5a15cc7348711006e003c73f8f0f15d2000c2b98e6915d63aa4088404795c61aac01740439316197c14280f2805336240018f0f001235242ed8c7506ce04d40d68e17001a179c0d182650c6e35743638ae1016a3a1c0108ae91d52264c1be802904d61d640218049012208940234049801235241b3813504ca264c70b89a51c5a217a023c00315d63aa41bd81268087012c0b6814908461584255402980063aa40048d490bb631d41b38135001a179c0d182651326385c6458ae10ed202fc2118091044a06b431b837d004205f41bf8e87024e2baa010ce1700062bbc0048d491d522b9c716804315c633f400882c9026a06b416082650c6e18f46c4899310be269404881a1044a011c6c48ae315ce2bbc0088cfd05920b04688858115d621044aa8d5d00123524010802902c61d3451b8c74808f000c7878e2d0ae6385c7548e7f0309010e6c4800315de2bb47878e2d15ce255444c85731aba385c57580091a923aa402180031d5238b470b80091a92176c63a8367026a00342f381a304ca264c42f89a50122089406881a106fe3c3c5758e7f1d0e049a021c04312ea322c1d6802d026a099436380d11326217c4d28091034208941bf8e7f012e06144c584ab0cbe1be4408818280872bbc12a816f0ec100e63df82dc806f38b423b402f81ea044c2f582dc805b0f8c0b480f0803f357412d801e804f3524363827d0129007e70b8d49125608ec0a940179a9211ec113814e8007000c57740159a9202940288711053e0582002c2c906ce0eb40c38cfe80072b9c00f84e715da0f542608003027202c2001c01f000a0054016800309ee009c57684c109ce0f5405887f115c62bac175844b13fa032428e886515d2079435c800d023e21044aa87c500d5005657683d505d6139c00f84c100122bac225802701621fc457189fd019214744328ae90d72001400682910aa205cc49a826f18ea00fc00a80b3072e1edc06f81d910821f1200acaed07aa139c00f84c110ca39a457485731cfe36246a4802701621fdc68882610fe22b8c67e82c9058209944c981f30b02005c126801500960034002829102462bac3868ef91e1e32241cc83610db20584743810c805b007c57684c109ce0f5443280c90a3a2ba4575895515d20e7442084ba80530b241a38d8902ba0932013caed09ce0c54573401f9b1200bc68880051aba00246a48ae7003e2bb40498cfd059201944c9826115c60b040f986c7005a1e1c6ba84ab002a39fc0138e6915560f54014816d09ce1d4c77c80430ae61b6427282f90a3a0bac0cb874b016204e47878e2d15d62b8c2c08cfd1cd215cc6c48e171082033c63a8017037a0d6401c895505b2066c0ea402d95ce2bb417584e707aa112c0ff87ff001a00b43e440299cd20d8200fcaed1aba011c64583ad01de36240178d1103320f8c223899306ca2b9c17584e70086003457080b307762264787844b07aa07fc0138e690ae639fc3ff800512aa012457182d3003e0a4409882330d022184397871b072e12ac71682f71a921c8402d847700960a2420b810301121b642ff85af04a605840eb8a2d11fa3a1c79089071216043477d802d09b200dc4208052803f2bac002800d15ce0bac021844b008e2b8405983bb09ce22640178d11004e322c3b483e312aa01241ea81ff15c603ec0318d8919fa35240a0802900aa1414348806d1cfe3c3c02e801f0212016407c8c7500ad0166420874d0e9e112c1ea82eb09ce03ec4aa889903fe0e7413c84bb14fe2a0c03c874d0e9e2b841dd800d016601fc10c884700b101fe47e85af0f12026c08186eb027d01e61dc857900b10176273800515ce0bac0178d110086009c225804719160034570876907c6255402483d503fe))) (q (q (ReplayFast.packedGroup 6 0x3c3c1d68e2d00ea03c463a813501a2002c0be8045021d006604f8ae6800b003400180150ed2001c0078ae900221ffc6c48009072a39ac70b8aef15d635247548ae704220064083828101ea17ac017874f0f7605c412b858f0a1a0edc35587cf15da3c3c2fe8c8b19fe112c15c800518ea38b403a8e7f01e213fc0f5813501a2002c15b816d02921c4408b4019801e2ba4003800d000600241ca8aef15ce005410883890ed200446c4826b1c2e352400980b50bb6179c2f6875918ea322c1b38025026a09940f9899306fa05f400c8ae9001a000c004839515de08441c4826b1d5200044c180991e1e04ac4c88ef91cfe052402286d90cb608940b24019825a099c43f88c90d0e00641f082e905510066004839515de08441c484af00c2260c2d780db15560faa009c00700062bbc0068ae7002a08440078ae9001200640018015000e003c5748011001a03dc434840506060bd40094019802e000445788670bd200f200bc69b05b9005657089750bce072c08c88af11660102009c00915d20e5404384af04d6114c0c5803b071200f41b1806f000202344648753104e04b2008c00d000600241ca84af04d62bbc0f281891396072c110822315c2036c197806115cd003e0018e2d1c2e00246a481b119160eb409a8aef15ce00b41328d891326217c008800f001a2b843b480070422017c5768c75041e009c0288d5d014a1c440ca835a8023003c003800315de00340d88ae115ce084400483950712021c257889904d62bb41ea844b041e1ffc02f80110ea607b450689830572035441682a906a600c4229801308f20534061826d036a1a3c18982130116067c0394011801a000c0d88ae10ed22bbc5738009000e08440078aed041e017c63a80271916014422583d51e1e38b470b8d49075a04d401682651326217c06883950712021c257895504d6272c06d8aab0022000c0048aef1cfe003477c8ae704220e541c48e2d0ae609ac7548001035202643ac89910215004600882810bd616a43a7801d0b1e0ae41c3879b055207ac464401180060024576800f15de39fc2578007001a06c45708ae704220e541c480db097a3be43b4805f18ea009c64580511e1e38b470b8d49075a04d401682651326217c06880c7010e22642b9826b1d521a6c01c80b50eb202f40db810a801f2bb40018aef001a06c457380110bb631d401380b507aa39a40048d4919160eb409a802d04ca2b843b480071c5a2bac42088990ae609ac70b8ea9002a07940ac84c103c236244c980d102761c44211800f004625c4048822506fe006400b807b0e260ae428e80a109b600a200bc003000e06c457085db016a003413588151df226440658016802b00440018e690362322c6ae80151df2000c5778ae7005a00246a48d5d0d8e0eb409a81ad1c2e099431b8e2d1d52008411d89e906fa007c0d08091008a089400d8aeb02421dbc06580168053112c57086a9080208a411682ed009d006644c800d15d6002404082450032155428e8028804700240f28aeb1082255444c800d04d6008c00d81ab015613dc28e80810aaa00a64878150802b000c00485db18ea00340d88ae10ed2322c5778ae7004e39a47168e171b120052013cae10ed2322c1a681f7018233fa00fc85f1b120de200bc0f31e1e0972008ce69000600246a481b119160eb409a8aef15ce00b4132800d15c21da47168955113215cc0038e170606219c6c4899301a2217c3ff84d900721a7c34d8cff040e31d44f2829702760de40078e2d1c2e362463a80091a92003457087691916279409d87111e1e000c7548e690ae62bac73f8110800f000c57186ab006e004400389550606219c01c4007800600246a48cfd059204d40d68e1715c6001c0198c8b01e2099431b85810d562bac513800d0022148457484af0ffe059c043820501ce019c4f280b706fa3574570876918ea0e6c73586c7006e161c716885f031e05f40958ae712da25cc7548e7f1b1200ac34f851f004e1c4426c87d90fca02442f487f3044a0dfc229803f059a24d401a8571101e05d42ff82351256182445681f9034e038a008cd8915c6000c0048d4919fa0b2409a80070066322c07882650b02176c4f280b71c2e38b442f81ad0c6e0df40068ae10ed231d405f87111aba005c0bf8ae715de3aa401480111a223c3c00f825b028a0244112837f012e010a014cae3000e00cc73580471cd6000c754800915c6001c0198cfd0bb627946ae8e171a920b2409a8c8b01e209942c080b71c5a217c0068ae10ed231d405f8711002e009c0d6863706fa05fc5758e7f0052006c0908f0f02520452023c00919fa322c07885db13ca2b8c7168e171aba009c6a482271cfe00a201bcae3000e000c3ff80091e1e352467e82c9026a06b470b8033191603c41328637068a0df444c8e6b0056108c0be834b13ca36246ae8ea91c5a009c048822506fe043a019c7ff00062bbc2f381cb061a0edc0b380cd15560472003c00300122b8c355800d15de00cc001800915c61aac0068aef000e072c1f78188800f00ac716800680672b840e583ef031100ae6c48cfd191603c4571858100123524126831713c9001e70b8711005639ac0018ea9001239fc6a48cfd059204d464580f104ca36244c9842300660894003403383b60a3436c40079c2e1c44023800915de003401b807d0056) (ReplayFast.packedGroup 3 0xc943a989930456108c0d1887680332324096400b801e2ba4003800d000600241ca8aef002a2b9c1088389000a362404384af1cd609ac0d4801d13060a0403b812b1396004c21985db0bce31d40d18048800b000c00a8007001e2ba40068009072a09ac5778005139607b400c8ae7001e2ba4197800315de0f840008009000e0034043826b000a06e40a189cb0ea600543ff8a0d05520e5c00581070d6a08f41898aed06a20644225819f0d9d002e000800700060024006800f15d209ac0028ef913961d4c41380150ed200443ff8d891cd6385c5778d491d522174230826702e20edc0b387cf0b52322c67f817915da)) (q (ReplayFast.packedGroup 2 0x446ae8d891cd60034004826b1c2e352463a8367026a004c005800500060054003800f15d200443ff8d891c2e2bbc004810701ea17ac3a781710d3e2bb403a82e08027006c0078ae9000e00340018009072a2bbc00a8ae704220e2400583e105d20aa4000801104d6004c05a85ed0eb2006200dcd731396) (ReplayFast.packedGroup 1 0x15d6036400680030016000400285db032621a426c8017035e1eea002c00b00020014003800f15d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400044008806000088080000000000000000010004010000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400044008806000088080000000000000000010004010000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400044008806000088080000000000000000010004010000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 76, 86, 100, 175, 183, 187, 205, 206, 215, 219, 230, 234, 250] 0x400044008806000088080000000000000000010004010000420000000000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j11.mp hpred)
