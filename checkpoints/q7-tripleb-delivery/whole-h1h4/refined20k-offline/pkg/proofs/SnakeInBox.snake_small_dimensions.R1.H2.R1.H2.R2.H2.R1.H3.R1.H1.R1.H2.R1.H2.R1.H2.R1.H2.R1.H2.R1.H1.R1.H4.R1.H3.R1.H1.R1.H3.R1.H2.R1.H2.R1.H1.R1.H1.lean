import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c658c7)) (.fork (leaf 0xee1d439863) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x108175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x17627c4d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2cc52895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x14e29451883) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbf57723a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb6565234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a62cc49883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc6d8623e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x18620c21803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc357f23c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5b036)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xba56d236)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x112a23)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xca58d240)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc54831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a224446889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1c629c51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce39471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7)) (.fork (leaf 0x1762d459833) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb8569236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2744a88d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc8589310)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb4561234)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc4d82302)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xbd5732e4)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2bc53827) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10616f) (leaf 0x121812)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722a452889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc05792f0)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744680d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11b806)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15e2b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023846e8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10915f) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1422744d81d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0x13625449883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc3d802fe)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbc5712e0)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x115623444))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xcb58f240)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x131832))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc48831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb155b2b4)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11e88c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1d1)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4f01e)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x104169) (leaf 0xb956b236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x120890)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644a889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11f88e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1722d4598a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126645274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11d80a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xcd593242)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x17e2844f81f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a224447889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xbfd782ee)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2b45588d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023f460881)) (.fork (leaf 0x1762d4598a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x139842))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb6d66234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc758723e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x2023846f8a1)) (.fork (leaf 0x10d197) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622b454831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc357f2fc)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5d03a)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbbd702de)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcad8e240)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45a839) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c457891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x16228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x1c62cc51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619431823) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x87)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xb8d6a236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2744a893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x120810)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644b889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xde19c27847)) (.fork (leaf 0x17e2f45d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7e881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb4d62234)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11f80e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7506a)) (.fork (leaf 0x1e62ec59893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xbdd742e6)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15229c52889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108a0f) (leaf 0x121892)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439863) (leaf 0x122814))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d22a452889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4d897) (leaf 0x13783e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc0d7a2f2)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b45288d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb7d68236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc7d8830e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda19426845)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11a804)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10e1ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc4581300)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbcd722e2)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10416f) (leaf 0xcbd9031e)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d454839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb1d5c2b6)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xb9d6c236)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xc9d8c240)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 7 3 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb5d64234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda1341680d)) (.fork (leaf 0x17e2e45b837) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc658523e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xcdd94242)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11be4498b75112111ae3b087671591119e4088b731029117e559818f02aa073a22ec33308b7113420e445991ea23f45644457889e29bc558442191361082223c8e711c62b2221dc2f305b210e614c829b04d910de20188750843227c144441b8ce2105455c833307ce0ef203bc0770d9d1066558844d082f02040d144158cee2d6c338434386662ae41938343156e2934207404995622af420e80490345104e07580ed04e110465288424881f1ec44d68960881b20c441a826e88172ac40d68b010351101e188889b1129100e55a8871047221d21ffc4370d9d0ff614b829504d90fce13b827d04e10fc67a88f6086330c646d743ef863236b21e8c3191b550f1e18c8da887830c646d34105820a330a1dcc10519810ebe0828cbe875b041465e43ab820a32ea15cc2b919690e9615c8cb287330ae46584397857232ba1cac2b919590b061608c96871b0b0464a438b8582324a1c4c2c119210e161608c8e8703002c6434379860a30c21b8c305185d0db61828c2c86c70c14615436185be303a17bc2f717fd0d7e17b8bfc85f30be45f8430d85f22fba162cbe1061a0b145e94357861a2f3a1a6caab0a2108be554822e84432a94110412595520492087caa5021d015e5548056843f087c3d98ab686930bac16c43478cee2cf433a43458bd619d2192c67b0bb218f218ec28d09de20f4271431b81c22ab218ccda30002369218bcc990bc2326a18acab103f217d437842fb80ea01ba021c24d00860952176c63d166e18ea174cc0718120b2627c8aae8583322c14f8c8c857332a465581238bee17e4558812315710ade64c8afd19350ace6628617198d041665b82a3197102d629f80b51565034e63b8c7515f2312a005c00b18e23182005c31501a60c146198301184a0bec60a82f7180a041415b82b905820b24159800b1ebe3d745ca400b80162e8a159c2b317610b261748bba85830b245e442b985822f6215bc2b717d104161768bf681a70c1418082df05ee0be46238c49186a30dc6188c211846305c6088bff17e2034c16282b917a22f4c5e68bc1020a2efa069cbe117b6034c5564315860a0c0416f8c5b18ba312c1898c431862308c6078c0715ca3022189cc4b186a2bc461b430d861a2ef41458bbe861b0ae45e04305984e0a84614430185be0bec60942df86020c1416f82c505722f8c5f28bdd17a22f4c5e68bc102062efa182c2f917e50c0617b8c0085f70bec17c82ed17e90bee17b8c0285f32fac0018bec85ef2fe41468bfa85db0adc16f8be6856f0b0415b8bd685830b241608bc685930ba41648bb885d30ba41768f5d1eb62e4a176c00b17410ba61598bae85bf0adc1628bd4856f0b0415b8bc485830b241608bb685930b2416f8f5b1eb22e4216fc00b173d0b261598bac858b0adc15c8bc2856f0b0415b8bb485830b041628f591eae2e3a162c00b17390b061598baa85730adc5d982b905823d547a98b8a8583002c5cc42b985662e9a15bc2b705723d5c7aa8b8c8573002c5cd42b797520ace5548ba480172a945cb400980122cd400542ad80122ccc00542ab80122cc400542a980122cbc00542a780122c8c005400780122c4c0054005800a2b6400342a3800a2b5c00342a1800a2b540034003800a2b4c003400180022b44001429f80022b3c001428d80022b34001428b80022b2c001428995562a9c562427195522a94561426f954e2aac560426d954a2aa455f426b952e002a134ca89001509864fa800a84bb27c4005425993da002a12bc91f0015091e48e800a848b246c00542438fc6001a11fc7e1000d08f63ef800684771f7400342398fb6001a11bc7d9000d08d63e9800684671f4400342278f4a000a10bc7a3000508563cf8002841b1e74001420b8f32000a104c60d000d081e3058006840b182400342018c0e001a0ffc605000d07d63018006839717fc00341c78bfa001a0e2c5fb000d07062e28002837b170c00141b18a4e001a0d7c525000d06862918006833f1484003419d8a3e001a0cdc51d000d066628d8006832f146400341778a2e001a0b9c515000d05be26e800282db1364001414f89a6000a09ec4cf000d04d626680068267132c00341318992001a097c4c7000d04b626280068257130c00341278982001a08cc4bf000d045625e80068223125c001410b8926000a084c491000504162478002820712340014101800e122c00240ff800e122400240e9800e121c00240db800e121400240d9800e120c00240d7800e120400240d1800611f400040cf800611e400040c9800611dc00040c7800611d400040c188d6002205ec467001102ee22e8008813f0ffc0044093863a0022048c31b0011023e11e8004811b08ec002408b84720012044c2370009021e1198004810b082c000407d8412000203cc207000101ce102800080db07fc004406b826a0012034c1310009019e097800480cb04ac002406381fe0002030c08f0009017e046800480bb0224002405b810a0012024c06900010116031800480870184002404180be0012015c05d000900a602d8004804f00ac000402580520002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f92312c99b157111a64d18ab8855b0ab423446238e8e2aca307c743156514a615085288c1b21dc55a460b90e62ad21a6c0830699049609181248c130004107460790ea2ad2268c00309a10a9e153892086ab0d5455b42bd857a2ad215fc2bf15690b0e1618ab48c0b0a8c3074603851a01ba300c28b00590d761ae8ab686a70d4c55b435986b22ada1adc35b156d0e1e1c38ab887770eec55d43b5876a2aea1dbc3b71575173614f85cc834f069c55841a983522ac20d2c1a51561080e0038202835706ac55845ff877a2aea2fec963156d17ee4b28ab68bf3259c55b45f7855a2a42004c0091531179e3a48ab28bcb1b3c55745e392ba2ada06fc0df1559037606e8aac883f107c55e41d583aa2aca0ebc1d71565074e0e98ab28bab0a3427145d18e962aca236c74515650e2e3a08ab286db002423642f987160db463f80d319022ab46308c65189e0be461a80b5186d0db61b68c608b9f07c40ec450b9cc6142c73245cb95661d0c5b187468b9302c4056826c8b8f1d5c27b85748b8b33dc3418cf886570cac13645c3801211b2071c0e315590d1633d83448a8b10542a2867f0511170645988b7159116562ca8bde86db0db46344435886a3c9a2dec4351e490ba61748c0a8b0b161460d45af955e1c0436945ad9c2209fc70945ab9a961c146a645a99cc62284732420b8416147a2d3c24d0116093a2d2c68d03020a242d1c00504e116866c481f91b0d167e6ac8d5b1a96353469f8b111a6d16763778ab08b370b5c57782e08b331d543a143e793ca0f9c55c459782420e1a2a9c25515b6094224dcabb066e116e1f283b2870702cc0ec4381913a22645644371906e0d8622d8abc86272adc10d843306a90c161f6813b077d07e63bf8ab303f22ab2180c191031e09b216fc5f50cd90b1e16388a115690b0655b832707920d5215cc38315710ade145849a820b2abc36b8b570da503362eb86ce80170adc2cb810505720bdc65382c106e20d8400582df06020c146438c890626033461b8c770aa63022066cc0f18460e0461a8c75182e033455643819862307c6178c4518ae3184636436186c230fc1c080d318a50dc61c080d306e2315c637800b1911165e1598cd0856f338c6708597056e334a2cbc2f719460e941dc838d8566333a17bc38d0b2e0db463782f706e231622cbcc8506da31a4630436d85ee3154629831305f30b1461d42f7858a0d8462042c586da165c2cc82f705f21654162459985d230322cbc585183916565ed84bb17b9164e6ca80071b2d16466e780051ba10c465568e9706223a622c7c58f156e3bdc4e98ef88b1f3bdc1e68ef8886b2af479184351e4116367a082ad1e850de67a480091e950dc61b08c4506f216141808c2086c30dc42c682e906c116362c28c1e8b1737043e68dc28b13068c55845878bbe1b3a2c2cc17010630622c1cc7518ee16ec2da82888b03382c70f8e211c22384c7028b1d1bf915fe55c87fd0fee26922bec4a10ae1159e14482a104e11596251863e8ac717ac3394561886a109a2aec0010426083a2adc4f10db1156636a8aae8aaf177c36a450785ea0bac2838574873f3b741cf8ede8a9b048c04186eb0345152e55b896316de25922a4c86f1569151e3668aae8a8b19b40e386708a870a1c1408270835b06b4558454195760f8c1de4435886a14fc55b442388462af229fca4f155d14ce059830b05b5023e12a8043156e0d741aa808f00d209c2298c3c3079e2b1a297c7cb112914b655d83d3027e0ed201bc41304e200dc065452b823e068a293c09d15590e461c7839104e1149605080a504d9148e1a0833f04d9148655a887516de21da28fc871156914764af8ab684872254121888a8a3716dc2dc8ac88a3326bc4d589a9135a0a242d885178b662b2228acedd13623b7a288c8b511720a221e6c3cd1575143e1da8aba821b2adc1c8810d06b5102620481ce8a1b13b42b8450b916222ac144450789e62ad2282ccfd1a2503960728aac8a032acc309874a89ff2aec19983e309b113ee43c8ab4894f0c8425344f995760ccc270c3e509b1137e44a8b49112507460e88ab289bb267c5b989a281cf2ab40fb80e689b717542e644d987662aea26bcf0b05523c3226acb0d03a1134e2ea826e899f2ab40f880e68487066412144cd864e109a265cedd1dbe26fc4e0828889932ab40fd80e6898f039c55644c586422ada070caad15ce0382261c2db163e0b5a041c0831559130671a8e4a897f3a8c1538ea4895b3cb425644bd8666107225ccb21084912d637c8ab089670c9c20f44af95721f1c1068226891f123c79b44ad891e3cd2254c9ab13522b22253c433084d089e4d08ab8837b089c0de41939562064c55786ff0df1127631c81f50c6d12662ed8288891b1a8c2e6447b94d612320cfc19f08f5125e309876f0cfa19d224ac67d0d022b221c9cedd07263b7a249c9eb0765124640b8b3d1029123e79882ab1e6512362fa86ee891714dc2b8448991f6224a243cab3030e073a242c1a103fe0a22241c66d16be19ba117c22f0f9e2ae2240c1af051111fe31b8b5f0c6906f60de826e88fb1f14406447b84720a22121c243051111e60e98ab2886f10dc55a41cf839e2aca230c2ab08c1020e041850f156111de1938abc88eb2adc1aa835d00d20e3c138425984b21a0431e447382420dfa238c7c91115) (ReplayFast.packedGroup 6 0xc123c4c78915751e3e27b87650ae11e3655d814d09b11e2e277866a8f1305341f684d883d32acc0ee81e903a9064e2f481928f0f2ad4144842109ea18323c1c289047e08dc2f1443d94a210f455a47818bca06742ac477f904e208c564477b956e177c4e985fa814f1d5428040a38146029c13647798eaa1d043a6477587ce0eda10ec21f043a2ad23b9c8e511da12a23b8c3e707da20323b1c7af09d11d7e1e9803b04991d660d38aff03511d4e1f383b689c304ec270474f87ce0f8c406474b87162d84311474993c60b7a30fc61f0c3a09ba310c62107691d1e09f826c8e8b0c8c38e84a30d291d0e3d587b90c8d137626e8ab88e83186c30c826e8e7f093c58b82528e7b186426d423b8bf608ec28e47398bba19aa399c925124e09ba396cab509ea19dc0d886068e5705343aa86170ba11c7e1e4832a8e33249438c4137815204da38ec9ad135e0a2238dc0a70d6d1c663d684e886570ed458385fe86530ca4195471584221822253c4a715791afe20e853f831a062c136413783de077c09b81d8887b14fc21e8ab68d6f00cc0a886008d6b1f1432346b391d60bfc55a4215842a085c31246ad9566184c3aa85e68a830f2455d831f0a810ebe7598e8f075d1aae7348e7a8d4f38fc72c45a59c7e394a2d0ce171c5916666f68e008b2737b470345918b2616422cacd511acd163e6a88d6c8b1b349469d458b9a4a35021c2c3851a2506160c28cee8acf335c67744d7830a33a21e0ccd719d10e261ab86b71c310d5e1ab85a11c050d5e26b835707120f046dc44d78b1637ba1abc48d06ae1ad46bf448d88ca1acc6b4446587561ab46a943ab872a1aac69e4395872a1a9c6934395870a165468a438585f60eac67f42fb830a0e5467542b3851a004c1fe82fa830b0e141598cd88143053455981530b3100b61458051005901be14680a100ea06140374281850e207c41482810acd118e344817f0b49115630e8927053e17c42eb848c87f72a1c38c405987f60162094c4550251044e22a811287ef11941fb422388c6088a162c2c50d7d0c361628c65061a163c63e4385858a0e142c68c66886b135c21a45858b0a10d235dc4d70d751c2e2c286ba8df33b6477546f79db63ba237aced91dd11bce75c8eca8de33ae476446ef9d0e0f42376ce5f1ced1bae7308e748dcf397c73a46e39c6a393236bce371c951b567068e228da7383c71146d19c1e3892366c3ad1bf10c666b983188d9735d418c46c99a923572363cd471ab91b166a48d5e8d87346c698400b8016342a360c00b1a111afe6328384858b1afc1628c3c8d7f30e462843799e760de21dccf3906f10e9679d8f3e871b3ce479f42f785ee33ca19cc2f719e1002e17b800b19e90be619c8cda85ef1afc1c683b9074a0be417b8ca48d7f0ce466f46bd867233721bccf3d06f1123e797848e886b3c7c21a46bb9e3a10d22decf1b0b791ae678c85bc89af3bd426b45859de6135a25fcef10b090fbe77783ee87a33a541e843c79d260f1a188ce91097e0c4474e44bf897e3aa235bcdff0b43162c6f543ad9b7e0eb21cccdbd07310e5e6dd83968b2336dc1c4458b878216842c88db50b1637122c8c5911ba516866ee8dde8633361418c43639b060d8a1afcd8106bd164e6be835687831ad41e085931af616846c545938b26366235acd650d67353c356cd390d57348c353cd110b2b33ec1d5cce7072b0acc66a438598f60c32159c58f05660eac1ca8c9d18f20e12159c2b31991163e631858d98723132174cbcd05d10fc65e582e886f30fc41bc858d1e8d0de61bc8f4e87e30fc42c7858d1e89163e1bc8f4c89af135c784858f1dfd135e26b8f128b0b1614783858f1df9161626b8f1087df0fbc782858f1df50fbe26b8f0e87a30f441888ea087a312fc75643c7878e0c4474f43c7897e3aaa1d7c3af06223a6a1d7c4bf1d4d0eb61d683af0b1637321d7c5911bb50eb66ee8de687330e641d6858b1b950eb62c88dd8873337746f24397872e0e642c58dc8873316446eb43979bba378a1c4c389072e162c6e343978b2237521c4cddd1bc10c6618c83890b42364a1c4c5931b410d8e1f783630b4236421b1c5931b3d0d7e1e8835f0b42363a1afc5931b390d5e1e383570b4236321abc5931b350ce619c83af05f232841cc433985663332186c30d075a0e5c1c48c9e861b0acc66542e986c61614174835f061a0d5c2ca432d86722ae41968929156d1a7e78083e71e051a5e74682f51d15159602080ed008a03e412782f50ae9113e226844f0a5e2ae2083c29f0292047408344e980021f9c3e387a689c70a3427484e28ac719ec2b1450785e6141a28dc67f0ac914661468097010201ba266cabd086613320c1c0b3030607c40aa81d889b70a7c26d4323935226ac28d8518841f00041098323041d143629a850c8327061c0c941a395620ddc1be81a2862b07c418a445d88ba2af21d9c3b315750c762a786a506391a562b98b410af1109e55786d716861b52212c425157903962138abc81c30384072409585420252348c4251579107620e8abc8d1f109c55e437f86fe2ae2345c6f7156119e63798ab08cef1b4c557466b8da22aba330c6d7155d197637a8ab08cab1bc45584007800e1e5215dc2bb1569191e00087a685530aa44fc464592c22ada320c99d157118b64d28ab88c57267c55c4627800a))) (q (ReplayFast.packedGroup 6 0xa14563415d859616a455a4113822605724b3caad01c62b8426349659cda258e4618e7f062125864e28ede8eb31d6455845778aea2cdc2bb42878cfe0a1a4afc6b10d5e09ba4aec20705110b2e73182cb1cc9256e63b8c7501ee2ab22fbca470bed254e1c984cb15710a1670882851c250a0e70982831c211aae7088b1d1c250ebe35583ae8f9f23ec3e7467991d2238232ec65d16b219e221ec43d155d253629b84eb0d3a24da4a3cb650a8d0236046827090b32ac469a85ab0f6f34fc6aa4387917a1eda1bfc85915690256209809481130dfc04483868cdf17ac4f1866f16c619ca49fcaaf0dfe0b1223dc47b156124e6421884704dd24de42385090ba924d614a89338422213a292c157001a00cc2924931806609322cfcd5b0b3e34d469f492f83ae2bb40e7492d815e1802292c26d0a4a180230ac4b70c2a24ae25082b69253352c3878d4c9247094458a824e88c322842304921812e0264136491f9ce23b947418ed5078e247645e8ec4857f2c5415f491b89e60a2248ccab907ca0dfa1cdc39b13622ae248bc5510a9e09ba48ac2350921037e06e8aeb01bd244e041888a92231d542f2490f91f6222a486c7ad04dd240606780c712022aca47fc8ff156d242655c862d16b618aa482c3f304a1240e3ab84f70ae124063aa87410c1d23fe3228b550bf123e6001828891e7072c33948eb8f92191a0d3cab103562b9c0d348e791f614ba350c6a115652376309863c8d431ddc35641899bfa38746f4859883031a840c48ab082ff33dc67c817f030209c246ac21b11970f2412642b9824617d415c48c981de03c456347fd87922adc2ef89d30c6d1ebe4e983b689672af421984b28ddf07e43bb81aa8d7b0a8c144469f956a215c30543f187e21ff234bc3f10f5d16161f885848b231a5c37743af8d3e1a5c1d743ef87e20fba188c69706210c5e18b86bc88cb1f6c2c843978fb60e5a174c31705d211946b643998fb60e62366c7db0d990ce618b833885f30c5c17c418585d20c5c0c242f7862e0bda1abc3170fb60ba41ab43ab862e0ba41d5438985d20c5c3ed83891c59135e174831709ad123618b82e90919231e174831708ca359a1c2c31705d20e1217dc31705d20bea069c31705d2034a1cac31705d20e546a046c380161b0a385c3f10e1510d61f884348d770fc435d44bf87e212fa379c69f0de51bc634f86f0878f1a5c1e343d18d2e3a241e848c38d3e3ad245ec69f1d6d22ee29a853904dd114622883e1061e07f41b64147828e052c13648b9824206aa45bc31f157122d60aa815704d922ce2cf8d1f1a51221e28d84a30cfe221a387c7130e1e0a22456caaf0d3222ae380810491532ae4144871d0f82089a452c9e509b1222631f888796aa18e2442ce110502384a441cabb07da054426c485991d2216243fc503111d1c4655784f50e22151a43ecab3029a07bc0eb487b89421d9431b48799dba217c76f4877956607c404d81d490eb0ba418b82fb0b8a1412439c3d3028609ee1da8b2b076d09e613c827b158d195632a8b650b391a863508aae90e326c41ce8ab890df1d5455746c18f5a1472005c3170d8221c4672817b10de002a438c339001505ee0bd8cd28d3f2aec757832d1d610c5e18b8aae87e31a7c55d42e985d212941f8486f85f20bda436c09b028208e2430c1e5107a179242fc9cd13960a2242ec2ef05c51e6e3cd8ab0847301440184233847208cc44a4235847a08d444a40318062180210fcab5043e216627b851e90af2d0427d4853847a08dc305473990a62cfc39c485587ca0efa39ccaaf0dfe1ce2429caaf0dfe17742ac48518f96269a1e6c3cd156d07fe2f281ff0ced1e7655787650f39213e115860885ff0bfc4798ab4909b00d4300484b826a04c42b74845885610a2420cabb028620fe1e583b48faf19ec2f4834680df02040374761956607bc3eb42878cf60a220ccc88b0fa622540cc828884970a1c12546fd9da63b82335caaf0e0213d4162430d955e1d8437e8426858b2abc3358b530ced034e16280d3061920f62ef8aae907737c4702469399ee1a4c67c48339dba273476f417b99ee05ec67c47f78fee2ac2416cab905722c6c1c3482b9d823b4a410c38d07711fae16f85f50fd5206667b868d19f120466908d2890172ac42f48675040a12d2403cab10bd21a2c10286748a23398c2888e64900706640b98606833b06c40ce8606812b01fc04a4801928617923f1caaf0dfe1f8a3fecab91d9e0e4c37a8ed51dca1eba3fbc503112206c432e47f1912a066444547ed83c6077456347eb824e19d2381c6fd0e051f96277826e8fc72abc0f285d90ab11f8610085588e071c0c56447df9cb639c2038c0710c051f761858aac8fb736c410e8db28fb32acc0fb87d7829a073a3eac3e30bfd08b611686088fa71efc44a823d102d1e663cc842111211f460f884868f9f1efc40b47999692140c3cc47bd85de0b623dcc637025e18f23dbcec50f6b3b5477247b38616166a163c2c704e11ebe38584bf091e1ae41c684ad07711e9e2ef86348327061c55887931692064a3d2c70105111e8e0f88aac8f43184430a826e8f3f34a469f432b86562aea3c6cabb07ca1e323cec5d90bc91e6e38085030cb91e6621082890f7e22523cbc4eb0ba91e5655981cf160607523c9cab10bd21bfc3454193830e064c55847918796) (q (ReplayFast.packedGroup 6 0x151c10081c514352a3e2f085e481eb07b407a80e2951b2ae42f5885f044e08042a34a8b8b920b5a42fc1cb0412089a1c4c2f30ebd0d5e53a8a7b016a0d5c2d08a8107110e6e1cd82a110bd2a26515871e950f1a0c101458f8b1e0d7a542c06b04e12a063558dfc94ff29fc55c8f2914da3caa53fcf2908a63caa53dce2714f6389c41b8e2894f72ad41498e288b3f35142cf47dd925e1f7426147e184121f8253cc70503722ac2242c5e5090a19da53bcab5105e23a43034a759a1a06046874a7395760f4c19548b3956234dc6a188b294e32af4219828f083d27be19689ee94df02a417982d894d32af414784b294672ad417082f5146528b655e8a2d083928467698e6d1421299648e8ed48fd31f9c3f4826e94c71294126493185fa24c2530cab7135a17e2160cab704360b023a3c1450e8d297e2cc85958b2a119252dcab70436296a52ec1090ae11e5655981f112d61e5252dc43306b900fe01f857094ab086c12a46158a761fa430a4a53956e26b447f4a519a9606dc6a64a4f8372347c6a68d290f6d291e55981f101661e52520c1f10286077c04d81d8947f0c2c04e82da947b223c5bf888c94770f541db4a3995760c9c2cb4a258a7a2892323c26f1272191a51bc29d05ad289e51380b5986a30dc05a8aac939734ac69f8a04830306044e58ab2946b230c7044a3389ee1522518c77d159128be219832709662c3c3474a2d9652108a515c6a30d4a09ba514cab50a922dec3054a2781a63182512c75b08d9288e5598181083d288655d83c9064e17fa50fc143143b0f4c1db4a1b844e2dd42344a198292054421c413f828a04fc21c4041808201141284029805600a4128487785ce21da50bcab30eae172a2a1ce110a86384a50ac35f1aaa35aa509ce110d7a384a508c9631d811f6e133825080c30aec03082c286bf1f6c1af44658fb611921b1c7db06c51b2e3ed86ca86331f6c18c43578fb60d5a1c4c7db0711283e1e48aba8daf02c402786008b0302cc55643879be2382c2c086d11c661b5c72386e71cb6164473886f512f60e1c34b48119ab2167c2d5881087370e6c4388270865b0cb455d433189620cc2506c457089a1902505c70f155d28062f586850ce921f655d83d302860ed23b0cab310fa2bb43b0486390c62e14500480b9562202c5a4880694131efc44d84de940f38444148e12940b355c68f858c92bb0f541e485e290cf1ee44ae863c90c7219c43185e294071fa425b880c9403219c431851c93ff2ae43128b850c81029e34c8ab30eee1a845a880a693fb12c4414880e93f73b341b58ece93f3227c0b9889093ef2aec3ea8b0509fd1d761aa85e18bc22aba3a8c7510eba2b22338c4b10cfe19c24fac6b30ebd246e48d8ab493e719f4340845880cb2ac40f881a900ca16224f8c4211342140c2374069956e0b041e4806906b927be30b850e93db13dc2b7491b923610da4d1cab51136268a4f5cabb07a6050c28749e79572048448c49e580fe259a271c4fd09c5277e2ec86ff0cf618123d1c7a30f2916c62d885b709951f6e6bc87691aed0bde3ed82f713b233b217bc2f71a09276667b8cf9161633923dec28f0f79275e2f189b3970a14724ccc77713662aca354c99909b112f634c86a915622af4226828f097927561e48213049927363e6822b101911ce55c844d08e520964ee8825101d1f5619987d48473051411c4921924200324e5c6a9155d271e27685d4938b222c5bc888c9387242c47d82e09373242c16b89b381662ab24d8c14d03b126ae0f88aac89ab2acc26a847893530bd430347d18fa22aca4cfc4a3133d269633d85db0c79268e3d8869e9343108414487c31129267e0938888933b17b431548bd835e15ba43bc2f1158d1b2617582e083af2acc0e88af303ad1b1636486c51a9635346a18d37162234d2379c523083915ce197843301c9066e2b9819b0ae11bc60c3887687a30f44379439787a21bc21afc35f072d0ce619c8d048fb70bdc68346f3917a1bca1d6c8bd1d8d0c461888e691d010e661cc87db075a37ea4cdc3991bed230e1cc8df486230c4446143c79d0a0f1a4ccc3e71575265e05a8aac88a729bc2298ab0926b02d455647698ed22aba497c0b515591e0e5578ab70bbe274c3c0863d0ab204f410287828c8b03643224095803e02520c9c18103251cb63968aae8ffb0f4c3fe41e583be079441e863c8473026411c48b7957627ac4f188b70bfd21ce4398aba90af077c0f2883d0c6d1ce639c8aae8ec724943b144e189c22aea3bdc3c90ef51c7e0538ab28b2f1c7c55d43bd87ce0ef2207cab9089a165a159c40f156d003600682b2887f10f421f4031809e00c219dc33b12691af640f854310521af2429c92f156508de11b8ab5047a215c429474b8e962aca38cc8390e3115062a08aba9327060430b8731039d088610e82208acf0c5c2b340e3955a01fc07149378d3a24da4c6c1f903e2195632a8ab09313027c563452f8156180a205c1a908162ae4536852e930b174c2f24981957625fe1e483b492f73a0c1e346458c8a2ada4bcc0530c0125de252824c8c8b1c742ee864492eb175c2e643318cfe19ca197c32f066209b24a3caaf128e179249bc4ef126d25ce18582e292e32ab40f880b30616038a4b5c0ab015e09b22c8c5910de10b2e6f48df08063026409c8030850b145455c42838506) (ReplayFast.packedGroup 6 0x5449045258022003c29243998d960e6218cc31907311b3636586cc891f0c6436643a5891e0e921c6c48f07191b8e56186e295db2b0c7244acb9586391a19cc33915950bde17b8aca86c735c41b14ac59a062b12396c4030e59106e1ea841a954f2d0c55e4a41925e2a9a0cec19d156915ce2b98abc8de71bcc55e46238c462aca49ac93515d91f7629e87dc945f061c5204a1f945e2af2431ca1f15751f564318ab68de31f5455d46458de22aca04ac0e90c89007600e809486b3249c1ac4b1181322c4250dca1b1571029e0538ab295331abc49385f30e79043e2f0810e8283050454c4465967611924b6c96d1db90d4e1a98ab692db3b7c4b689c10485272e55886b10a121ddc23d43879a6e22cc4e58d6f1ad60d8c1c34a018ede280253fc0f301c10c6e53f8ede809b013407c831a9523020406e424b81f629d2066c0cd155d00e601c824a8bef23c42fb4a4f9572286c3168a6d0a9928fe081880c918f231c23243a385e628fa09cc13915210e861d183a104e119565588a6b0eee19524dec7770d321d32004ca67001100fe01f8250936f35542c740f581ea2ab228bcedd1dbe26f476f84cb0b6226dc28b4041949e272a014c029008203825a2c9631cda2ce67278e5686bf108438e8b3905110d26147834885d30ba41af4b4388660ff45554b418e3a18b2085c10b04dd25be76f84cb12de21fa59fc89f0c19162e282858a8d1316343448504967b23ec5014b3b9a3e231a523ca47156510d625f83ef0869291e0c38a4696731f0c3d886268cab17d432a4acd9c3a2b321f8c91d07e12cde0788ab7064229d423a4a4f95be35520bfc505000a293c0bf4b3598ee03e463a4b3389de147a54cc0af15312ca621e84330a3d2c6e63a80fb16352c5621e843309092b7e2d58d369043352c6a681b7836e20821fcc25b15bd04a655e8187145904961fc81290249206669b8d55140a206449441b99a96353449481b9036e168a575c3ad1da91a6e252857086b31a6c58a435386b22ca41a9432f865e15724c4ce111c26281c4c4481990321412471caeb0ae11aae471870283132b34355818896630a8c1384b2f9ade0d8a311c6990eae188a595cd0115892c9e70d8acc870f230c1af83868d2f387c3738ac30b22391c37a8e5b0d2d297e2828d2a92af25644ab851e8b7b14142c644ad8b7a12b22d0ca5f0b412c962cc8a130b412c8e6f98e049643395c48fce1b159a390a113c71d044d1a2667b8cf902fe0a843444697923e1a5a58fcd6b06bd2c762828d2b1a7d2c6e07e8ac685a30b441264adf84aa2b7c129448d891a11923dac6f5123a1ed434b43a7874e0ea41384b198eee1f5a1cdcedd07363b7a58bc81f0f9d2c562f989748d6f013c04c86b6962717642134b11806600b2587c44711c1292e5258a4515912c362cc85a096170454339419d955e13d40ce82c48d3b1a6c34e826e96070bcc12649698f6225a206fc0df1559130e16d84c313511ea63d4869e96032af41478a2e8b0f2abc52685868f3b352c53c8d4c80131df4004456f826615ba396caaf0eca1e74396828895ff07c405981ce95fb38443bf8e128b9b17bc2e64a8f86ba0d6421e8a8e95f7242c56d47c18f82207c4074af9956628ac50b4af78cf6176431f487f913e21fa4e3c6b1138d2bd652b8ac8838f2ae44d785db1436071c1764af3955e2934578c5df128d18e605987d0856b19fc2518638854b0a9415a8aaa95df117455c4aed8a7a1f445564ad799ca2b5a575c12d0ae90b9e18382e705b52ba627b80cd949a033235ac5391176103435a4ae785fe23a416c4ae586021072571c8e90ae1271e28489c695af135c56b4ae1884213cc2904aa78a7a2a9a56ec82f0f312b6e17f88e905b51ad63d686b495b3164437a482194f209c221ac4350b7a208256bc5c50a09298655b87b114c12b564d1891a8d1b1eb428f46898d121a3414448f3840a23ca26ecab90e3a18b426e87c10bda0a22569cd4b1aa92b463d68a2a952b08142a348458d2a129454a8574808f1114422402f805e011a567c1190add29fe4db89bd159126e647d89b894f71eb41bf49bf937e0a224c4c81f0511024643b8ac704aa0244171442b957a10ac221868e903b1c0437f8703103a0a22410c48f095a208235cc6b90959024e12682510126262253ac42b085e2b1a43ac43d149a0d5202bc4bb00ad0e1e53d8a7f070d02d653a80b510e90fc653f83f08d2f29fc34b45a194f61682174c0b514ea0ba2371ca7b0dc5130653d84c0830b02d40c243ab816a29d41d544d7816a135a246c0b514ea1232463c0b514ea231a1c2c0b514ea0e1217dc0b505f5034e05a80d28a0b29d4282439594ea02d41ca46c394ea1b0a005ca750016346c699448f94fe123a256ca7f09592b3653d8e30959729d468c4ac594ea345a561ca7b1c6500fe01f8254952f13dc3ab8a97025a15c254bc7570b8e2a5c34a4ac19096203a104c2090c811d76082875c957f0d741b2868e808f011c3004aab957a1a3c587841e955329b44e24aa7955a0c2c16b4aa583fe10da132c26501c11216201848495470b6457a82e0807f0bfc01f4aa1861602cc16b4a9f957217ac4d78a1a953b06040c385ca953706cc0d247a58dfe1e9254cc03500592a5e2528a9585fe0932549c035016200b23aec677084e10f43ae4a91806a1b5a100cab910be)))) (q (q (ReplayFast.packedGroup 6 0x23aa016cabd07da071c53e8a8316a2236c46288d7069e0cb4199832706822ae455b802d14320b5421c87af0516014c30088eb094a1c6c3ad82230a1a134c2a5402d869e0c9c55b833315720cfc19681c711ae231446688db16a22a0c53e83ed005a0d3c1a0833f177e2ab2016c75b0446287401687af15722adc3ad822311d62ab402a830b0f960a9455c838714d62672016c327156e0cb42a585db07da0c9c55b8a1d06662ae41a0833f065a23ac5568055061617245b987cb070e2ac40fd8a9101ba0edc0408249005a148a1c3c75b138e29ac1208741026626821a7c1c711ae0fb45e38bb509b204ec51c8ab7069e220c1468a1902922ab45b982eb155e2ba42ef8a4d10f624341bf434f87da2ed426c813b0eb628e455b8001155e13dc2ef887b1456161a152cab103f62a420e3caad06160fb40e3833f0682172454582db143210e436b8249076d071e0e382990536220a120ca6b10fd071e1f68bc7155a0c2c3d98aa305ae24bc056884f15721f2c0e384d9110604ec000824107da136409d8ab90eb60bfc5e38bb5106a2f143998bc30942066c24e835f0fea1ffa120c34f0eb60bfc1f68bc7176a2f0c1208ab115560a9421e89a515a90d3e51c8ab6838f1fec4278ab9155a1ecc3ad830b05ae02b44978aa305fe0fb45da81c7109e2ab418582d7125e1ecc55182ff07da2ed41c38791069e1d6c0998ab9153229ac20684a10336127438e857f06bd0d3e5588aab069e17fa1c3caad0f662a8c17f830b05ae24bc4278ab9070e1d6c21e885b155615c455884a1153210321c3c5151d9a02cc6b0875b18960fb45da85a91c9e3c5c63080d3062e0bdc0058e791d7629845e084a3094237a424c840d060a1b24074850703422a646698e390b06353469b808b016a1b1c697848f1dda0e1a0e3cbc3038e28e455c875b07da2ed403e8a6b179229345574bc989b2220c09d822d026621fc24c41c795622aac152843d1346246c56a84990f220d3c1de81c68ff728e455b42418eb629ac120887f094212741af87fb13e11ffe3ff82b6978f0f542ff4bc594722ada5e1c3ed026604ec26c4bc1833612641828132909f2ab418582d7015a01f4427888297672abc2ec863d040a109a5d8c5d916dd2dc627b858689332adc38e85fb14c21262590c87b04dd01f603e8abc882f07ec20b49b392c62c8473645e393662572043c14d16e21caa03ec5e3064e2adc55785df065a0874526851d07da1ebc199834100fa28645568055010d2616485846e926f153c49b43b9884e18f43dc83b88dfb2ae476783930df9178e51c85e28e8b1a8c4c245e3843a2adc1f68bb7155e177c52685e30a3a2e1455c86130eaa0c145d987b908422ba427b887b0b0e103425e860a89e705445d842b1956207ec5dd42759dda12fa120ca99138e09ba099c4a30d2a04cc44442238e8a0c8c2798576810f0c2c5b9808705620904110822304e92efe1798b7292c3258476e4bbd888a14c2118c449088614c2117ca4d043d088e117822304612eb603e83411759287609d8a1c97772ac422681210b1122e6558844d1171183e3aa8a2b0c1d2ee669487b78f6e2c7a182c3d30609022e2b385c51655021e043808b04e9279655680eb13c92ede4e985fe976b185c26c488387da220c5d884d895232ab40a8814904da17245484a8b86162a2a5d9cab701d204042ed88670bc52ec60a4826c8e37014c38d4baf864e17fa5d6c0a308752eae574840c97533b341b78ece974f2ab407580e2974b1d5c5d1c53d0c1d2db65b68aae874335541b140f998ee31d407c83a097431c042ad43a192b60e8456f4b9f81b217745b24b9d921627125caca2717290f9e1f38aba9737387c3714b998b2a16ac5574b97816607dc4c94b958ace2caa40ecb47156d206e40d881c96e32d442f3451185e62a8a1d2c0d70a210de61d28378912322445b8888e97272acc3ab853d15a52e460c0841c96fb2df45574b8f887a2aaa3c9cab10eee1a643c94b1b8d6e10ea56fcb1b18ed163e2c78adf05d12e363a383b497171c7439989a6971339b41e34b87813a25ca5c1c9ff0bd610825c0c99b1c112dfe73783c68a33063428c4b7d89ee1d5c0ff4793956217a437f879296f70a342914b4988aa09ba25acb4909692dce2e4897288d31c743998468967f13cc59f4b6f8d321e942134b6b8f9623ec22a8b6a96db13dc3ab894685bf187c16f826e96d7280c1374b69831a117216fc4b70eee0b7a2a8c5510a9e245c39988eb8f5a23aa5b2c6990f4a1b621dcc20508410e361c683b88b432ae42fa8b468a0b14142d04b638bd61902569cab30d321ddc2e84a058f8627fa42cc7e7140a1fa22d0c58d0b41173e4b585ce82ff05fc5694793896a2d243c9468790b22c7a342c6850d0e2b22294c4f50a0614a21b7c37706de1072596cb2d083d2ba655786a30eae2ba25aec0d307812d6e70f8aca96ab393c2d24b53851e0bac5514b4f88720d825a6ca4d15a92d2e38e8850940f0c041c140cd955e1a8c0664265964e2b3450385991252165212fc25f04c9049609283f4968f2ae453587cb13fd2d0e72e8e7096770d9c5474819831a206259bc0eb01de03b459b4a05922e24da40ccab103f610620bfcd37156220640bf8a04923703a406b891a938f14d44e34a1194223b82561c43905ad24862ee8604909f0a6442746cb8026) (q (ReplayFast.packedGroup 6 0x2d865b0863484bb203412e8814973f1f9c23e4b6f828a2132577c9e315de2aea5b4c45314592d8e55d83c9175d178e1e685e2938316ac4948ab10006294413841f38f86228c44a409983e60fa404c489793822d8a294c7a5084214a41444691957a114c5358691030e2ac208dc503113e225a052c0a50066046a4a0c30f119121560f182ac901709bc3e28646900306041b0473b95760d0419540bd8a16000c163406d80da02ec05e8ac688f307e43bb847889bf10843df882f09bd11ee22984b887d7250440043df956211ec2818a6b0bea202c3f582890e3a1f0c4d343cb957a0a3c0f0cabd060212ca0b3cabd02ce2ae419981e0878b10f4347420b957a0c0442241e187a621520edc3df07d62b1a0b3cabd125e0f2c0c3814303de07640ed8341020e059c19541db957a24bc1e585390a6a1cec5568143126a2da455b8b6f05b20bfc1058b69156e050c4978abd0796061c556893516de0b5c183830f0a7207bc0ec81db03c22e7c0c383c5158e11142168422973f2eac55a420b96a62abc55a84f715d2293435a820b11752dbe21c804f10992da655e8327108122b655784f111591cee196873310822ada1e5c73b07962af25aac43913710f2e19383cb02860ed239dc5350a7214f4558892f157a050c5568aaf0e762adc1ac826f16aa013c4264b55955e2d4c55a883109ee29343d6851f10fa2b9c59fc3410871207e147886e893f127c25582b684cb2c9c132881f1c212cb65aa8e6e90a706044294845957a2cb421142bd8702211415e4b098b620c6a582c7410c6d0eee55d83e506660eea578c02d15750cde55d833709b129b650c84f88b870a3c2e14485956a14f4474875709ee12142e34a31894a15e242ac13b10a9114e2298a6d157120b63098345140228c22a8c9a9043a09320d8c1b10e3912a63b4875703a10ce619c8cf705ee0be46698b0919f1056e30b815a835310140d4438589522aba174c82f0aa104961f38124828f0ba4020c3850081046e008814680d72ae4558811b034e01ac416430989e60c22554c101173d2a5e5b78aae95232af4147841c85bb23ec16e4a238d32288a114c2291575004e0098aba80fb01f45594a1d974a2aca48dca1d1575229e5b48abc8ed72cfc55a400993c20022345c0ff12350fd61f383f489732af425c841c8cbb1974558438b87162aca04bc297114d01c604b8070896b2ac425a868a89db1dac27649c7906a271a163c2c71cc505ae091816b0ce50fc655b8ebd07e1139638e82890f8624221fcc21107f21c52182c4e50609121647184848ac32aec26c8b050bfd115e22b856080870f240214a79879217fa530c3c71cda39bc2d48e3b0b4929563ad849a94a72abc515886f0bc9283e3ad88e2940f060422b841c93a713cc27c460f8c1e2aca4cec2a30a15149e2ed82ec838322d426c41a5941e0caa085cab30e82183a02fc1c10215016e02f805b03490b76485852705b925f610e82ba858f39940ae82c692f32ad41778075057524361e98922836b104c0da88c8871711b45b3838a91eb29ac28189c491d71d6c30988868937184c4d243359576126c19a826c8803112c5de41a9955e10f420085470e2606a2463cabb02920d041d948af95760f24193832a914f01d428c488387922952124c249155d0f364e983cc90ff2aec1ea83b490df10f4555485b8c2e0ed2427c3db07c22322422c8a7115e2b22408c76515ed1ffe22b841c8ff70f9c51047f59572278c4ff4475956e09c410c847489bf23ec26f447d91f611f23f2ce6f12c51ece164886f0bc91ebe55b821b00d112064718480807f154c01f407b89762032038c07b00e1023e030808e8f231dbc3be83808d9327f421042bf8f021f84144401d94f200720a3c14712f10af655a82bf05791b1e69488b31a8a20422fbc1230bea16222d0cab913c616822ebcaaf0eca2bc22eac4f711d215d21cac99705ad0106513831719da2cac695839500822aba2e1c2ef170d163e35285d48a973b344be8ece878b2aec09d83df078a0eda28ec5d70fc912a61d5858e88e734dc463431b86363b72184c6d704d90c1627e85d4854b2abc2778af284c70bac46a422b8f962aa2016c02d157908a60a683b682fb0bfc551402d947200b206fc1f7140d0266184844b0b8501f63ad8ba280ab23d4254404981321802016cabd0c262ab455b8aaf149a177c3aa807d07da01241968333067e0d0455c817d07aa1ebc0a884f300ba00b434c8229155a2ac404081fb00aa154c13180de845313dc474853d0a8e21142b88a970342128438e82a4805b0fb40248aaf156e05f43d7814d067e2ab41a0815100ba00b45d2417d865a2adc5578a4d0bbe14743d6817d145621ec1f68a1c82fb2adc557875509ee161a02ec439151501262fb8aaf0a961b1c352869915622ab40fd818100aa2adc2ef8755060a18f4024887b0e65012655883ed1572103c23988b9089a04845dd806b045208ac024805d09e609c40be81788d8f2abc3aa8ab709ee161a2a5cab707da2edc2a545f7956e0fb45db454b956e2abc52685df0a3a1eb411d854b0eaa0c14433878110f628aa2bfcab70f62294a286c4c10dcd13b64e885f6869f13b42bb40138026005c1a744d385e610e45c3438785420fcc129434f8682220a152cad111fd0926277858684471d542ef863c838f13d45b24053924a) (ReplayFast.packedGroup 6 0x14245568ab103e2061c2c44b8d87a62e325f2caaf09ee29342eb4bdf9a7e0e823dbcde916b62b2c4428e050b8a29446f88a5f0f6d034e0698b2b158a27645ae4b95826e2f82361ccd30b8a2e52045c6c30115012e6f4804a81bf163451386c51166037a4cec99d1575061609b8184959738845654aed9c422bb2371ce210dc5266e70f8aec8da3266c3684bbf9336382a461c8c30da12dc64618e0a86c7355c1b14b1f9aae2c7a19cc3391a592a2619c8d2e80170ce400542f785ee34b2513c2f71a5d163617b800a816b02d42c64a0b816a34aa2b3ca270acd0c5e513831681a7034c2b3489787aa0f9c2ff46478c8e09ba2f1c5e3156d021e0a98086906b2f9455d46b18fd22d4a1b0c3611579173634e85cc8d5f031c5df42df8d621abc16f4485890a2aba405c7e910150e165448ab2808301041c247bb96e22aba36bc8430f75188e3118ab289bf040426f44e3912e2ae226ac83509c500be0578157005d014e41880528803036450543bb8ffa0caa18cc29d127214420efca39156d022e362808a83b7077c26a414b8776358c6008d2f06322cbc68f86c681bf2cbc18c408b97be0c62025c04b05ee0c5c0698c608097002c68f8d2d0d8a123c3668d631ac21b1c55e8abb0eb6037c5578c03030e022c0698c5f145e334c17c8be1029a28e427c8ab7030e168402540df955a0bcc05482d905360a6445a8349156a0b9c36b814b1472037c21d8301155e2adc0ee81e3118e1cec60184f70bbe29340ed8401023a2bcc2a381bb034d1b5e5f082f919a628bc5c388731562168455b414b8066052c36b413781a60c5a045c31701162f8409b8cd298072ac469a85ab179930060058d2f0d892ffe10e854897fb0f9c1f2866c88e72fa455843ab875611ca5fdcdfd1c0a01125f2c3d317c92fe64f18330959f04545674905879201a44824bf79112045420a495992b22cb25fac90b119e2fce17982da833304ac0cc4b9993c619c41a28288811f2adc55a821b051e023a239cb9908e5168e4ad8b350b46160a5f4c9e305bd2f8e0cb871c970f2aec193887c96f72ab404d81f113c928a601e8b0285c3152451482ff05c12d8610e838896b32aec1f2891a965b00f401d8636950b2adc52686c08bcf2fa455e43f18bce2d442e843c79c9e3af47228e571ce60e5c1f883c7150a16a47364ae587ce0f8c40b4acd95ca2af2542ce3b0d4e2cb2489c3810e0e1082267c707070104ae095880c83132abc27a8af2808b0624593402b805601140704413955a026c20984ce8b9b09bc2e985cc8383070455d48b994560922214c333085116665938acd1502166241ec2f3170d1d8655d815709fd1a0e515869d157a194e5238ab08c9328ac55744e9815a244c301440f96c218ea1ddc2f7062e289a158c77f1245076629e8902811319c45ac8330809728bc0a681ef013607643b08613009620f43b4814d0ca618f41e683bb17c5012e3b0814d0d6e012c1f6802d156a025c29183b2809728bc3b08613029a07bc04d81d9107a1da455786b711f60ac447d8aaf0d6e05343b086490d06194c328804b0f96115420787cb029a13e44ff80890fd1103e4068771005a0ecc0bc8ab4856318f41e683bb15721f2c22a82b10cca20343f48b7b10fd0ac65578ab908aa23ec5eb89390f9627fc0448b6b0e6613a44a584ae82f3025c2914089955e0a34352852304922fbc55a404b83de053455c83e502420ccc22682b1117205e4207808900fe012c5424bf18ed21d540ea4bef88a612e25f6c30b01660a3c1714beb98ee31d44ad85b514251e9e1ea83c907a62adc3b287a6941704045054557955e1d942ab4be9866617e2295cab1089a14aa5f3c03b07a60bcc2d344d5828613525f2c747076d2f8e4f18ab897c333942e28bd297bf1b1c5974bdd8a7a2b8a3c5caaf149a1e2a5edc32d153d2f1e041848886c314fc1b04ad795ae163251dca3b1575267655b8bc70bbe275a3c5caaf0d4a1e2a163c99d058d2f66250888897af1f2c4f18a02921f040c5dd46d38f96243a368c6d10da62a047044a05957229ac50286fa8783289c1e0487590ea18325eac21d0c192aa63ab84f7149a2aa243ac21d10e92b0e09c8ac28c4714f431146d58a7a285a253c28f094d1a5e46186d51c12130434b417f82fe2c7a33cc82f0cf12cc64ad8b351662160a5e9cced165502e605c8ab6869f23a429b834e95432a8414c805c97a301d43014bcf828e37c24ebc9d7156d1b0655b89250d81218e1f388628c7318e455947bb91f61f1444546478f761eac3234bcd9a8635624efc5e913bd2f2e559858097932af40c385f8978b148c3c44bc384221d7a5e0c8e90af713dc2bd462b95760fb448d4373865a048c1b9862a977f1d6c5578a2b0bbe13ac2f24b5781662ab2095c12b102d2d3e55d83e309b11bee14487a50a061bea2feca0b0a8d17e655e844d09710db65a78abc86530fa4225836c839b2a7c14440b98bf22d5c2fe40b7816e073405c83291575051e68f85c5028d1d163a28aae839b073455d83c9076925fe4bf8aba977b0f9c2b04249955e1d541244bbb818e03240e5c7e911f620320e2c1c503951afe22986bf157907d60fa82050db1118e67c8cf71a9635343ce871308c52ebe30b84d88397072c2ac45cd8f4217325d5c1e303b12e964e0859497473814132cb2704ca384a4e0c79d1381))) (q (q (ReplayFast.packedGroup 6 0x29c558844d08ba104410f82cf1195118610e84610c1918b60ab861700fa2acc29e8ab700460a2c47d862d05d62352316cab5105e23a447087e70c9118a62248443158d17863e3812a8bb7114c25c4417882e2ac22e0cc031a421b1a2bdcdf116e114063ab857a898728dc26141ff814e34da05bc0b7125e14020cec19d151e07fc47c83908b3b04fc13d459b8c262c622c9c191116916261e085bd0b2a37f45868beb06ad041e4758420811f2adc55a843305d6023a007c00f0a7e041a2c0c2ff05d6147a2becdf30b25159e06b89f9086d158e21e884482230444559452b9dba272476f43bf87a60efa289cb9b09a21b8a271c5c50b7913865ad8acb09a32a0470240a5814a09b2259c3c91106248c359869a893b129410cc3c9043109461f385fe843309dc10c825088eb0a2414384a3109616ec26844738ed21d540e8431f863e0f8c53c42c18bc2177c55b8433058111a655c864109c626fa1fdc46915710f162b38b2b158a27641e0436f92160b6a0acc87102b104360868474869b347c5578a15163e16ac69b85bc866310f421141b188a609e40d8888c85bf2f8c13c42af8d321a82155c8fb033109e6229844d0c5906ee4d7871d084213d40964173888a112c13c416d97661e04144871d12d105664b180bd1cd904b655a8a4d0c1504463ad8500818f031c0b68abd02220ddc1be812d02220ddc0b680c7029e05bc55e832d08120a3c1248ab4825b3004559411182da031c0b7828d15762af419684d902220a3c14c8ab5116a0924559411182da031c0a7816f157a0cb42848ab1089a0cc42048ab2818f031c55d898f130e0cb4399811107c62cf2088c5610e660cb45db8baf155e177c43d40c7955a11cc0ac8ab3124a1d04399828b157a031c558816d010626444c383c502220a6421c853f0a5607e425b866c822326442398733130e0564559892502221d041e28497018e2ac455d8451157a11340b68083065a2a8c20e868f03022abc21e840905be177c3aa8173176e15641a683db06fa0dbc289887707f612dc15581bb0ac61c5a088c4730e660a2c55e80c7156211340ac8ab302da020c4c78991130e249419689f70ac213841be837b096e187c33681f9155a16240c0818b0a7e2abc21c860915461a3c15782ff156a04b4406811102121444481447382da053c0b78abd018e2ac4226815915660cb4204815902da2af41478ab502de092455944098d1e2abc21e85df1221031e0b6840902b22acc4938925018e0f145f444098a121cca1e2cabb065a0f94270832b175e0f5416f8aae86a322ec3ad857c85bf177c43d4159957a0cb40ac8b4f05be2ab20accabb02da0cc455885090e660a2c55e832d0f1a263c4938987096e0d440ac81550e922ab421c899915460b5c17f890b101a0444358810914de2ad43c78aae86a30cb455e84d906f60ddc43f833115621e341e2818f060210e43048aaf01ca08741a8843d0bbe275a1e2cabd02da26444938987124a0cb420e84250a1216043998be9081212dc0fc848286632af4196878d02da020c4c88987089a061c20e8299053607041be8c010e6612dc24181f90dd2162216fcabb0ec2055455042b78cfe2c2c44442058b820a1a0cfca271165066e145860e82db2ab455e819f0c52067c55d8abd05be0a6455182ff02da0cb42ff83d50ac22ebc2398ab3131e262c49389c51216166c1ca875b0266066c3ad85db093a0bb425082050f161cca0cdc42111221034250819b06be1fbc3fc82b685bf2aec55e819f02da0cb42ff83d50ac213645d784731566263c4c8898b124e261c5c2859d06620b7c14589c511ee1034483888f0842227433d8563134a1d443fc82a885bf24944c3898b132211cc559898f157a2aec0cf832d02da13642ce82df0bfe0f542b08baf078a2954259462996a62ad22cecb9d09e6286405682d689670db41b88149111e0cc421042df95620b7c2ce4473833e0cb44c5898f02da2aec55e84d902ae055421c89b9138a2d4c55a419f957a11cc559898f1316249c4c386d3105e24e455a828b033e0c0425b833b1775067e239898b0da620bc55a892708321fa449c8849131e28f40b6853b065a2aec559841f087a12cc5e48ab1155e26444c384b7175e1e344ce82b717f219cc4a185630c52067c4a34473931611cc369882f156a2abc55e832d0caa1134548481b878216f2377c81b0f4911ce55e898b13222abc4928927130e0cb43698849105e211c49c8ab516d60a2c49983c48833211c369436f956207b454d416d957a0dbc20c8aad16a62ad42398419157a05b41b78aad16a62ad40c083771322262c0968299078a0a2c124873288e72acc0c38be5156104b655a890b065a1a3c4e183950b3610f455782ff1206171c27b875716fa04b41f584211465106647d816c86df0cb455d83e50832184c55e836f06ee12e455a829d06fa263c4c8898b170a223c44f889b050e2e645fc86ef0842176c200860488332aec55e836f155a0df45598419065a0ddc25c8be51569106655881f108320a6445a863882db263c4c5816d11150f160c0853f060230120b6c37b157a263c4c5832d053a05b438a89c5156905b655e829d06de06041968377078a2aec1f28927124a11cc557816d0bbe1d942f244738e660a2c566836108e62aca5c6cb8d15753016559859d95621ddc2ce4c018106) (ReplayFast.packedGroup 6 0x2adc28a8ebb1dda38e40038e791bd23b3466985df01a608a470987f300a61a8450c83ba835306ec47f40f3811e199c3ab865b0ba1023e55d814d038a2ad451c800715721d5c556808f0e62116c0d4408f96ae2aec0c381ef136205340e28ab514722adc52684f7000e2ae43ab8861055a023c34f80f288b729cc09c869f167e1a820d4cab7156a1d5c4cf85df07761eb441881bb124a06a21ddc6a3157628ac35085b105162cfc43f408f95721f2c55b8a4d09ee1d5c2ef86d90776023c1968925124e21fc2d8408f957215fc42f8421051206840cb8507011e0b6c14e89848777177c1f38809147611541c5c0530b61016e69b805a861311bc227854c85bf0c9c4bf4229833e037c5978696838b2af40038b53155906a655b8a4d0f5a23fa079c4b71691001e0038abd1472168455b40078cb6001a073c1c50f020a22003cab1157a14f433387570976001c145810309562ab40798aad0eae14f455e8ab115720a3c55d8a390ffa2adc195873b065a0cfc291853f0b92025c04087cb0992180c16485710af223142da838b0e3a08a41f380e681e72ad427b80f315c6027426480811576148c1dd40e782a209e43a84007957a001c51c8ab7157629f45418ab10a7a2ae433387570f96039c2e881810d461a9451587331016000438c8ab5051e19944f184b10fea2a7c2578aad0bb622a4191895112960d040d484f10e2e159418440e795721f2c55e800714722adc29e88d7118a2ac43ab873716ae19944f184b108aa1fd416f8abd030e2aec0f789b115721f2c51c8ab7051e2fbc196873d01ce1dca16fcab505be13dc5268a9f0bba147c1a8893d0e2d039e55d814d030e07bc55c87cb09760a342758797060a020c07380c5055a1c7422d8601149d001e3ab86670a7a1d3435186a50fd228ac55e8ab911f624e434d88e111da2aec03087330c8e202c332865113c612c454f8009095e001c14446018a461dd4349860082f31adc0bc47739016254450d40078646001c3b947518246105a0d4c32d157227fc0a8845309e22ab421181fb010206a23a4c3630b560e8239ecab913fe114c5f78331065a1e040a847178ca223721b1ca5f06c5001e38480068d672af4199836c8d3f2adc1a88a4d10621eb4539869f012a046421046a189ee1d5c515810302fa2ab234dc8fb0fd219e2135c26b15e9010e55a843300851a4e25287fc872313dc3ab8391055a027456d4655964e2bb2324c0b9087a25f2046cdf1011905f6288817c88c329040be43639a6e34fc23083628c5b0bac5b944e18b8a0d32039c55d00e62cea263cdf1098d098e69b8ab11bd228d43db84e10d260d346f8417d82fa15c2047c2d915ce0bcc2bb408d9bd22e8c2e285bc80c32adc19383c9011d010e55a821b04c6220c02180610119016e52f805a8b73297c2c5411986820cfc08c8115155a04e45a985c9167e10ec55a8ae713d916c63a08b2085bf2d3455a42bf95721fc45a041b185be06c2156c119055908ee2fd823b057d159601d8a30867b0cf41b045018ad61ff2263cbbf09c112b645182a688c3347c2de445b957621bc3bd832a87df2aec199845a878f2aec193883e81e723a429e875701e607621c8c119022a14021b9c03b094a2f721a8c32d14e50b0e38e8372855b04542bc4265895a3bb41f74263956a086c21982c2844f249c4ba419b924e1cf20a3cc6101a6347c6948d3f155e2ab40a389b7166a06e20cacc611bd22d6c2708beb179d01960c3806480ff2ab403f80eb098d033e6f485c506ad032606480cf06a105461938333044e2ada06ec28f05d625ca00ecab70046098c55a88e902ae2ad4559882f11f614f400e8aaf02ae185c0cd87e711c100965868a510f3a150a00ec15702a22abc5598755156e0f2400e8abd064e008c30b8a7d0bfe0f9c01288d50e7e093455a821d105e099c3e588fb13fa236c4628b1709221e1c41188270bb20d14416870d0e46109a012c15715662af455b8327079217fc5a88151155e007401380250516185c06e81f90e3e0e141f3884305d62ad41678a07032903765598ab7064e0f242ff83e716a22abc0538ab10516099421e8433156a037455a8ab30e4620bc179848481bb0e1441c83450ce21f1c0ce82cd01b9099655b8327059e2aaa0cec421178d06561a2867102d7108447340f381e62f02078c5b112a616e418d40ef91661b1c0538d2081db171452f85c51ac22abc0538d3700b734fc1a6401d82ae2af455b8327003a29c455b8ab30a7a0604088877716022ac200ec15715722af40118649156a16a44178e3902ae2acc3168eed150629f429e81450eb63c5c55c8abd156e0c9c66982f902a22f8451385c51ac233940138025004606040888aad18c207e43b7877716ba2ac469b88b301be297c5978d3f155e347c1a684f70b7a1b442608e4f0dce007421e8a45171e2bf41e486f100b62ad455784f71572113455688e9156e0c9c2ff83e107b60b4c16780e101ba2e9c07880c501da03bc59b819507220ab42308ac680b737f46258b811bd22d6c6f88e5b1c0a099416982cf078e03842d385890aca208200ecab5157a055c559853d028a0604088877715622abc27b844d03f21d6c55688e9105e2adc19386170d16121410f84030c0e1cb416282870f22228415a84b113ba0f540b5819d00b60072324caaf156a23a44178ab7064e)) (q (ReplayFast.packedGroup 6 0x278c50c87cb03521d5452687190b6222bc1da81378492176a043cab914da01d455c833307ca2edc30982230eaa200428883ef0c9e021a08ec075156a04740188abd0712084404b85231719047655e8149156a0fb40bc800715722c1c35b813700ea07ec04b8523023a2d4a0a4c6b7156a01d412286b702f2001c55c8137156a02740a48abd09a608d458d4245957a025c29183b282f32d640bc8abc84530f9435b8335076505e61f78ab5097a1d5419983e5013a054c3de8bb7010e193c1114137956a2af4177828f05ba1a6403a8b5302f2207c09b807502f2207c5a986990eaa177c2ac86df04b904de55c800714d61f2c3aa85df1532156418c86df0ee2021c26c407580ea00b409b416d8682134a09bcabd155a01d45588229026e04ec0d487cb14d60bcc0dd835100760f4c122824f0eea20bc47d85b110520afa09bc22915622a642ef875503521f2c535813700ea1a6414985df0eaa293434c80c707ca0ccc3098bb702d90a4e1228293105e24dc38c82e911f61dc44738741014228ec1dc4229957206ec2ef875515720f94199809d00ea293455882f30c262edc11187b9038e08a455887550bbe137c54b42298a220dbc41b8a09050d01d655a8075155a170c55e4075955a2ac415d8abd00ea06a455a828f05de0b7409d87cb0a2206ec1e98775168e20342f9822880eb0aec5588a990bbe1d5404e8ab505de2af414782dd03521f2c53586990d6e144418c877100ea231c46c891708e200043b1808304da25e45e8843d032210142ac8bb50db60fc203acab10d3204dc05082bb157a06a455a828f0a2222bc35b85df0eaa0bbc16e87cb14d61dc426c8a3b065a0cfc291828d00ea180c4d6840f057a1c9c4568866881f0a343a587790602210c274431991a6186c3f442bd826e2ac455e8a990bbe1d5455a82ef051e0b743e5869912020c644058635129e156215dcaad156a027415d87bd15790aee5588ab904ba1ddc558425d957a1d5434c808709f104de5568ab1026e1682122c7cb157a06a404e8a6b05e61adc288836f106e0a6c14c8b3f1432278c5a3880f0bda21fc3cc8b8d027a04c42ef840e826f04dc55e8a6d0a21071e07f81c6826f236c53e88d715062ac455e88cd11be199409b871b0026134c5564137957a1f2c55681370376246c0038770826f177c3aa87cb14d60bcc55e86990d6e239c36980830a1204dc1998b3f0a46001c233825d048a1c0c21386610ab22ad4164843d0d960aec15e81910ec6159209bca6b157a1f2c3f888e70eaa1a64328832b07aa177c3aa88af05e61a6406383e5026e184c3b686670f72119c38e86008ca3001c233825d101a091445280870eda1942332cab1157a237c34c8ab9026e1ddc55845658eda1592328c6990bbe1d543818ac914861562324cab10242206231bc03d049918d636d86dd1115186e284888a8c0719242fd452b8d6e05e4296852a8c03177c5db8b2d0bf602e45218a49043a1dfc1294229955a1fa4146822885272a6442c4235956207ec35b85df0eaa2af40bc8097023a2c1c30b84f300020a545db887b0c6e15ac529411d9562177c3aa87cb11f62af41d983e70ee2203c5dd87e7034a21fc51583b50c020a4c14a83fd0a7e0a7c08e8bef0fd208d444584eb010606b4330870f094604f431a46018eaa21bc35785db8e821e0a2ddcab11a6a16ac5ef45b397d60bea0ecc8e903b103c658485b301e116d622d81468b63203c5bb8812809f013c5b7416d8f7205b22bfc61b125515c600586c51a3e0ce2007c341001d15963a083f089c7138c2ca452b812e0bf45e1826c8a0f137459344e78f62152226ecbeb08c913463dd80c9145513261378741125506e622d81b8895f294444244ab93361344576445b98ee16ec63a441992c214ac56444018eaa03640808bb0836f06dc33b43bf894a248a022cdf31c0a01121ddc391161900866a684011a95007e010801f0a850e4606b80d91311006e07f81011311006600c801b0a850e2e6f484c684532aec35b822886bf2aec0c88bc48453148c539421589fa139c2c7412792f63c5c3da4115824e045444441bb87ca0ccc0dd41c594d6142420c41bb82760efa0d4c1a914722adc5268007018e06ec0e28abb066613dc3ab83ef14e6185c4cf85df0afe2d920e2cabb156228e455b8ae9117600044e98a6d114d06ee3338007157604dc1f781810d32286422e8ab083532ad400381a9097a2aea0d4c1a90a7a2d4c55641a9800e199c09bcabb02331cac1f740f38b32390a047c2ad0511014e145853e800f2af40e28ab500a6271c02981c5156a28e455b8ab9000e14e4399853915721f2c5358699149a13dc3ab8a990bbe22ec35a840d0db2202440282150dc2222a003cabb038a2ad455c8053155a1f2c5358a39156e2aa434c80070cce1d5c39580f30f36023c48587f907220d7a047c9c5026e29cc1a8891b0232023a09bc699149a13dc55c87571532177c09b85df07ce202451d838a826f1b643708b46811f0f9c26e4053838a2ad451c875700a61a943dd8ab680a72aec0e28ab514722adc526800715721d5c02985390e66023c351872f1456103434f87ad133e06a2047ca39156e071455a87570f75014e55880f31576071455a8a39000e2ae43ab8aad18c2116c09b8ab101e63c5c0478d61038a2ad42d48e4f15762bc46fe8ab91472) (ReplayFast.packedGroup 6 0x161c039c073156d0e1e55c8abd15762ac41e98137027e1172035cab900d6150455b406b8d2e23ac309875b155e2af455a84f70d3e2ae455d86f10ffa0f542528325156a108455c8abd0666293427b8ab1089a01ac1b8860b134626a410e838705111a7e0c085868d371eb40964697957a27dc55c4693956a1d1420689a881971fa406545b3956a13dc3ab822311120f344e784a51226034a2adcabb07a61d1c09b455193122d6a20cc87909e2156c0d087090aea239420c43bf88fa09ba1abcc4b19a60f1418b819f165e37a451a8b5b0b66098a012cdfd08ca00941ab427d956a13dc19282b5086d06e63b285df0a360b1c285827d134a2bdc1e683be81a7154430540779562312c18b819f00ee2cd4069410d92b6043203bcd3718960c5c0cf8bcd037201da344c08913be0a2233bc1b90b291996250878e840b19f4340820481a7034c1f84661815e013a02fcdfd00bd19763f086408ca313c445543ad9c9e0eb231aca511429176e30b87570bb62b4a2dac7cd08d101066308d3718960f0468f85bd156216d4020462389ee2b8a207cc61155a1714207407f80fe34fa30dc7650bbe1b3a301cab3132e1e8a2cecab507021672300c3910a1517ce55885030e021972214c42d088610a22f6ca6b0bea1ddc37d45e393c61f2c54f85eb065a2fbc3fa45db827e29022ceca4b0c0d108e21684450845163655987770c45122e275848a850b0a1475d457f96720a4a2bcce4f05210eb65c483ad16fd159e1f38a9e8acb2acc4b587d0821b2cd4086452b879a0caa282c3271555038e18380e289f32ac4137895f0bde12d2172c2f704f5038e17282e2809b038c026827083830a6c14c81c081ef05540ab8aa081c72ab407b80e2874f3b7476f895b166a0e9a06ec0b301b9127e672849e89d3007c34444e395c20a220c2cab3157a11740c2829b053222d226fc3d30b39136673c8126899337f45978a3507162d6c50a8021110912ae044815702aa2d543cc44a7920e002224fccd30b8a206a243c0451c8511ae4f185f50905119e5ec826e866f055419b445f83d60752207cb3507550aee76182ba881704d42bc43579bd20d5a202c2af0df21454767428587260a121d6c3ad058d10064b287e502ba2c942d243f1862e2f821f6ca891165017e5c0805e87b32704271411b905e046a1ddc42f10a9046e535811a86bf11ac1dc417b82f60f12052c6ef0f9d010e0218031155a2acc0fb809b1576117c0a687d907da064426c833f014908a60a683ee834b10cc1fe884482371f2c47d811a80870d7c0188ab3155a026c0fb80431576117c0a687d903a6121c0c081910ed22ac41dc8a6b0f962c6c35b882f038a148c45282ab0fd206942f9822910390ee637f8b1286bf00c45598abb029a13e455c42cb859612aa02fc2cb0a25010e55d80311566010c556809b0fb21adc1af404380622acc55d8aad013607dc22f805f156e0c9c55a84330d6e0bf43d783fd0085017e1dc8abb00622acc556809b156a07dc3ec81910f7a05342438ab103a6071453588fb0f961adc11483010a4621fc00088a513fe17cc3f4826f0776203402f89fe8777243c42b43b980622acc55d814d09f22ae2161c245071902366f4808c817b3b3c55c8b7f14ca1be412e838d048a12fc7728ee71dba3b7c4198ed3073a3b0405e82c2875b0eec2d2408791621714043436f807a2bda086cab707b204320bdc17b17a50cd61228378863f0f2452d4319848a0e32188c5bb1469034e069817b00ed049e37387df0b22049a018c031156e28e455e42e98df20abc1c98ecc853f3b0414f42dd9bd2230a161ce6d06210af61d686f685770eb476b42af923a1bda14fc91d1dad0a4e72e8e728523396c376427b8b1a1b12005c00b0d89097678b870a84933c5c35d42459e2e1ae203dc9e500f505461968150847703a42b341c781ae071a11ac9d3157507ee1e485e283cf129c55e406580ca2ac20d4ca251565061657f8ab282f3034435741538a7215fa0a4c401155d04ee1f88ab2826f09ec55d411d863e2aea084c2af1565036e06d84de819b185c3a9407f878a282a03dcba700fe242c03d406f852201ba065c8bb099102860f380ca810f284c282403180622aea03bc185165501d626086ea80632ab455e811d00ee2d84018813b149a027403a838905e600ec1e98b59005a093c55c80070f9614ac1a88775010e203c3e0880d105229cc1938bad012a20bc4608786810f23ec1b74077957a1adc179811d005a177c3aa8a4d013a021c0d487cb00ee286459f843913c621fc14f80a10d4a072c1b7880d115e1b0408440a1823a00b43e586b7167e278c0d4809d05e605241b7880f143221fc2ef8755149a22bc1da86c1026d01de08e80870f961adc17985df0eaa293403a81fb05ba1444417871901420cfc29183430a7e0a3404085190e820b2403b89470a8e033451589170fd2127c3878759081606b4229889f05850286043811d0a2222bc38c882f05e60b743e585df0eaa293403a832b07aa178c3d880a10d4a2e445038741089e1fc43dc82230faa2a5414440a1810e04740168511065622bc38c87cb03521d545268179010e0474526802d0a2222bc2ef832b07aa1c6417982dd0f9606a43aa81530f7208ec49389170142236c3c1881482f3229409b85b0821328ac0848b0482931adc08e802d167e))))) (q (q (q (ReplayFast.packedGroup 6 0x142c0678e430fbe0cf218fc311157a2aec0018ab9066612e41b2831f15762ae418883e3157a000c1678ab306422abc7768d6306662f246728c4b07e2347c6948687062e289c2e08b2f04f60e6416e805f1bfa2e041a3887315710d1e63085ab1a6a127c2ca8df317f60b2c2bc8cd3078212e41b28edd1c9e17145f28de91c76162472186a70afe021c5348eba863f0c7c55b424b92721fa4125431195722af40018abb059e2acc1908aaf0b560fc418b8a2706662f242e0827b1ac62cbc1cc8d350b8a33941d9814319a60f0468f8a5f093e1a1c2ca86d11be62efc28980dd0b5616546f98ab9157a2aec19983b302aa347c3b282c10c2e050c28d8e4f179234d47768dfd17f60b2c2bc8311030217fc5b183d5156e3aec4d28be50ca2142c4c48de91c7621e43ef8b0d1c860cf635380868623347c55e83fd0eca16ac55c81a5156e3aec0ae8be51bd213c471d88791c8615fc18842cf957a2aec0018b530c2a0c8455c83330c261ddc3ad833d07ce0f8c55780a7059e055c1da87fd094a24b425d866d0bde253419dc7e9077d0b3e1908003157a2aec5a9833b15720cf41f18aaf0666029c5e4875b0a7a184c4de8a8314fa1a64160877707ce19c42cd8615129a23ec1678abd00062aec5a98ab906420cf455780a711f61d6c29e8613137a2a0c53e833317921a64160877707ce19c42cd81c902aa12e40d2847b07fa0dd455b85f30ac6057438a82890aae0b2445a87bf0dde14bc572808311a2222a167c2cf08a6296423d83010322000414a857309f203941da887f156e1e9437783ff0ffa088c2b4855f095a1252167c61511b60b3a19ec003157a2aec5a9861315720ccc1d9833d02ae2e4c557433d957a2aec0018b5315720ccc1d983210676166c3ad853d0c262abc05382c10d3226f45e481c902aa146c53e8a8309720ff40d28453083e2adc2f988fb087a0a242ab87bf0dde037446d849086772af455d8ab906662abc43e80a686432af40018abb16a62ae419983e5155e0ecc0a6861717250c4672b8086859f235c125c8fb0fa62ac415582890f8a1a742f9415d8ac6251a043cecf072e1bd405e825d0b4a0e3412284bf1dca29945c48e631cca057404341b78c8e09bc14485030dad049e0018ab9157a0cec5598757051e0bac3ee897315a62dcc058833d156104364178a36810b2ad4526868c808b2ad4474882f0a7a238c56a4003800638e455a81b7010a2abc2d5810d156e3af472785a91ac60c5c1f88a271a3e1b1c597808b1572150416e84c10dce37f41c98d29156633947768abb157a3b3c0228ab315760ccc43e404599a617141e0858b069a0e2c3ef83970dea09741c68245097e3b945328045171104365f28ab4810b06dc0018ab5155e1a640868127156e166c3098abb07922ae42a0831707e2289c68f86c71a522af41998eed026e05540ab81c90872393c3ff82630109049e5578757156a13dc2c3410d98960c5c0db83f1144e347c3638d2900062abc34c85ab0eee339455c8abd15760ccc7768e39156a3b3c6b08b2f011617140538be50e3e39e455b8ebd125e31845b1839305ce393c1ed83e105ba16a42608127071628542c583c109ae334c63b8c7504960432131cabb079204dc45b84aa836f2ae455e8abb0666000c55a8be50b2e2ada096c4e31569048655a8a4d107229ea042cab502922abc34c8dfd157a2ae45f28ab706421d944178e79053a0c5c68f82e509ee38e4767884506e210f42dd85af07320b744c484c11bd20212022ce571c8601142ca849f1a6a061c0c24085956a16a471c8ab71d7a0e4c190812706e20c445ad4073825e15ba035c76511d209f2001c00315662aec55e8ab91562061c0c2405399a6347c69b83c100820232001caaf157a000c55a875709ee014c457869f156d014e55a84f70eae2ac40018ab902422af4324844d15760ccc48c841107de22bc2798ab7010a177c5c886ce800738e41f88ce507da15c41c385c519a60f041b1839905ba130455c8abd15760ccc55a8eed155e13dc3ab85a915623b3c001818b0d3e2adc75e8041072625fc5b1838b00a62e3c21c8e4f003a1362029cabd156a1d5c27b869f156e0f2475e818115720ccc2d4874500d60a74206807300a501ae55c839303023b3c2428e791c9e049a001cabb1c7201ac62583f119ca0fb42b883870b8a334c1e0836307320b742608d3714be34fc55c8abd06662ad47768aaf0eae37f42d48ab1089a3b3c1b8841100062ae455e8abb06662ac42268ab5155e10441c384f70eae161c5588ab506e2268c2ef88eb09ee1d5c34b88f1036e2ad41b886130246047c1b6828b14561eb4096889f08420a1c19286a1068d06de2fe81a680072adc75e839312fe2d8c00183c915720e4c55e83331562113455a84111a6e0fc42e28ce519a60f0452f8d3f07da0d8c71c8ecf17220a6c14c8e4f1a3e22d424f8d61163e0e2c0938e7911d20764167821f12ed000e00182ff11d237a45518e7905360a6472788b50dce35842c8805b04c6318437a8df10fbe38144bd8a651dca10d437e8ec112ca395c72185070b31000e55b83c915722af41998ab509ee2ac42268607043e2a3c1b4838f034e1b3c2ec8421000606da350c9cf0f211a5e55a84f70a3e03245684387956a2af41c38ab1155e2ae43ab8181157606342ad83d3026e0ccc2b084f7027e) (q (ReplayFast.packedGroup 6 0x184c5578765156a13dc0018a4d1346177c2c388eb0a8e1c9439b8b99094e1c4424a85b2830b050455b40e5826a039455b88fb07920c9c240885b12fe055c0aa843916d22e3c53b84030d1609f4396843717320e1c2f587250a8e061410440e595762ab40c381f10006278c3e580b3155e00d43b28ab509ee04d455b83c9064e2d8c42d897f02ae055421c82d905ae2da45c789b91352101c072888b04fa12045cc8083070e268437481a30a8e17ac104434f956229ac5f28ab707920c9c42d897f0112055c0aa84391372005e44589f1002e1b941a24141864e25fa09acaad03e202cc5578765156a13dc55d8a4d1346177c2c3851f0d160a1c34b89930c7a221c0c2893d032100d655d8143155a2abc55a84f701662e1c43e887310c62adc196833f0682293454f80350282017418084a915e6011432940359576218c1968a9f156a2abc5268aad0166050c27b85a11562061c52384a915d2011401a8831106e103445d8ae714ba11ea01ac0030f962ad45268abb07a613dc09a82ff15ce2b6c59f890b006a034c364824e826b000c3e58ab5149a13dc0428ad5117604d21a1c3d90eca13dc00180d90a36238c23a834f0ba6233c4b883ff04dd07ee2ef8a4d1576000c3d8834303f60caa161c2bd058511a6199845d07c60702165cdfd17020b2a207cab509ee24bc45d8adb01090d76234835c875717141d543d991d2103a00fc3ad123e007c00d83d8804b37a401243ab98c2347c5578c4b0755132659784c889cf0eb448f84e90b290db671c83ad1cae0db2149ce57052625ec1e88965057a2bac12443199cae1bd45c4831889c72aec55b83c9064e2abc053885b00061fec0c085f50eca2ad447484f700e6138c2c9897e89c72abc27b8abb156e0f2400185f504260d743ae86090e0216d2264c38b0c6a1322268caaf0eca2ad409088e909ee134226ec48d07590a161428ebc801705ec00544d99512002a0bdc17b15110c665328318898b22144d944c18b720d321abc7df0afe16a41ab41b7836e15fc72b8a6086db38e41b6400991fa002225fc53d09d6211c2c74073959e01cc33944ad8d362ad223ac0d9159e11d2255cd1f05c9121e55a889b0f51023e0018345011e1512240cacf15810bd647182f5154511ee00187cb02fa26e451f440b855a203c098840a88e32ad452684e6886b2ffc54741358962238c17a8adb121627f4407824f026a28c20c8cab5149a2a7c21b40ab9566064405581ce883323ec5eb440f8a761992165cdfd059637a441d42359bfa2c8c11a43ab8756103c33b40258b8a0092200c57d01e50ffe0418470849716a412543bf877e2ad20cec8fb156220bc151819d0842113c03243ef98960eb426e891e877f10dc2108874870f1d942ec862f117a0a221a7c8e90a6e12041a7436d870e03a41b643b980220c021d6cdfd090d0e9647482f50a650e3e38689bb0c090e1e71c8ab512ca0e941b6cdfd08010da652684c50821056653286f904ba0de4122832104ea3b7c419815910550cd600f801b17490926190824906690c661908249063108d66f4823486cb39e45a28aea86af38ec48f400380062ab21a3c2870a4e0a2219ec97b07a20cde37a825d002a0e32161c32104920b0a148ce4f0521033e55784f1019e06040ae432f9a3e1b1a00aca6506420912008c011002a0cba0bdc31702f60fc213acee704e90926772824886433b9413a425d9dda097218fceed0b090a4637182908623130414842cf97361b9a165c6e30dcd092e37186ea8477297c2cf42358b322bb20dbcb271c8906963f481b68317178c55c41658d3217b2026c04d1559049e0d28abc81cb08ec55a40cf8ca22aba05ec53d0c05022e2828abc810f0f8c2b34077866e2aea00bc3b9155d003e00b800e80bf0e6416e4053965e022c16e402f8c2623b44728ac9092a273c111400380062ae455e8abb06662d4c0178ab10bf2062c0468bc915662abc30981271c9e312c18b802f15622af40018ab915760ccc2fc8d1f05ee2f245598181031a2abc3ab8c610b8a01dc1728d61165e0e6416e87bb1c76130402f8dfd1a6e1b0c6948d3f06ae15e46f486130582146c6698b5311f614f450b8a8314fa17442268eed051e079c46d886f1d7610640298ab9089a2aec199823513ce199c33489cc80a733941e080531c8615fc72b8397017a021c2d2802114a2168c012408d95762adc4bf801d154d017e0178ab1157a000c55c8abb066617e40c683d30ab604dc0b2821107a60bac126402f957a000c55d8b5315720ccc7768ecf062e0c8467283f1144e09ec2e282cf1566358c5e58bc91a6a17045978399155e16ac3b282c1019e055c01784ff10fa124c4c0887f1bfa0b746698ab71d7611fc1e084a50946297c6f4892d07361a1c25d805f01ca06043dd8d1f1c76127c046838b1c8616542bc857f072e1bd412e838d048a12fc7728a65075a393c72b40e595662f2430a84b9039e114c0fc894d090617bc2f4824a819f000c19082cf15662abc2d58c4b07e20c5c5138ab9157a2aec1998b531792170413d8d63165e0e6469a8ce51dda393c4a6831107ce0f8c1ed83e11bfa0b7468f8d290d0e017c5c0831f03020c040c88001052a21f43d0871519a6127c044837506ce0f042ca8c610ae6039476e8df317f62adc75d843d085a10c41658be50e722b7c2bc8de91c76) (ReplayFast.packedGroup 6 0x11e007801515760c9c4bf815702aa2a9a020c8a90e3a09e42fb4029935e277a00ac00f002a03745564015956e2aec00a8ab100520ccc2d0402980820ecc00a8ab1156e16841f38047155e0054558894d000629ac47d87cb156e003c063837b06d60ddc15c84190b9a269c25c87e70bc200a438e4041801e2abc55d82c10eca011c00a8ab1129a000c53587cb156e185c0a1815702aa221c1fe841913c616842fa80cf171500a60c085f2802b2abc55d876500da0ccc766833f065a000c0238ab7005238ec62583171a3e0b9417b807319a60f1436380ab029a185c45a8ce5051a171420c89e3153e168444383c11bd216e41b1850b1a6e02f402f8075002a039c6b184550fd2191c63080411252160c26e40ab80da2aec1a080730166011c49a8aad067e159405589e30005039e6fe84e11076007a00ac003156e145475d857f002902ae5578abb00da0ccc003804700062adc0f7800f05821d94196818711f61f2c2d88bbb101a1f9c51580ab0eca128c057813d0c3218fa055c0ab0e82072c113828f11a60c2415f823d08a60cc407340e58b8a02f63cf8dfd0b7a1d2451a838b16b612bc4db40b5918617141b140b3808e312c18b8d1f05ee334c1e286c7155e2aec3b2806d06663b341a0833f065a061c6fe8003156e145475d80291c760b9467285c50832278c54f85a1078237a469b85b90e9216f402f8a35155a07c42b2845511d6142c05587e90c8e31840a381951252160c03a848d075a15fc00ac3970dea393c12e8e57071a2e2400a40ab865a23ec00187cb155e13ac05586a503620412039caaf156e011c0c3806d1576050c1e9877500e602f40598abb00da0ccc55b85a10286000c1e98775065a2a7c0238419155e061c03980bd06820cfc47d87cb001e114c05a8003083223ec3e5812b08161f9c275826f08aa159455640b5955a07c43ca896b08aa24e4055826f03961fa43b184bb09220bac42682550a460a04040806481672aec199832d0006106447d87cb155e18942f88939057e02be47d80030f9604ac20584eb0fd102ae55d8003097e153427e815080e71da43ab81d7155901b60078aaf15760b043b2818700062fbc02388fb0f962adc20c89e30bce062c3fa85f112721b4c0cc87e909d605bc2f2828f10dd011e0078b53155900a655e800313c62aec02381430c2e05340078aaf05821d9428d802902ae05541fe806d064e000c2198691105e1f2c47d80731576287a039c0171561011e023806d955a2adc55d806d02862f9455881f1155e13dc3b285870302293400782c10a8e185c28d8029105e000c3e588fb13c6179c0c5842111ce12241848bef032e0542036caaf00522adc1ec84f7155a2f945588765149a003c55d82c1000607c42c38181105e23ec38c8a2b0fa202ac057852310fe12e44eb8865089d011e16f8aba8053003c5568b531579003e55e8029156a003c5588be514722ada007caad005207dc55d814d156a061c007802d0fb202ac05785230f11003e5568029157605340238c4b062e347c17b800f19a60f143638aaf0eca37f455d8029029a2ab455a85a909ee38e417280031cf218e4727822914723b3455b8ebb0a2a07ec5f285871bd234dc5cb87350f3e04cc49483a100be28d4286833d0fbe0e2c5ad89b717d602d4630400f957600a40a68aad008e2aec55680290cc22abc3b2818703ee053455a84f7000602cc31c838302ce05a4007843915ce05f406486310c6628e455b8a850d06161a023c63909a2077a01ac0030f96238c57d840a80532abc01a876515762ab455a84f7000602cc03683a5061604340398ab5155a02cc55d806d061604341d28aaf006a13dc0c3809901ca2adc1e4832716c6143c42d83dd01ee055c0aa843912e62da45c7804714ee100c10f868b10ee0d0c01480f5086e0a8c408849d04e101ce5588a6b0bea2f9455b83c90ff60c9c08e850f10b603dc0ab815500e610e4092843d09c6107a092caaf0eca2ad427b8a77080609f41c3894681cb2ab40f880b3155e1d9455a84f7000629344d185210bbe161c09a868b050e151c4c9825913c218f444389d1099e04b2036caad01662aec1f88aaf1a3e00d42e28ce519a60f042dc831705ee1b1c3a48765156a16a427b8e3905ca000c02f87cb13c6039441788371cf22b9c4dc8e4f090214340c28ab50b520c5c68f82e505ee0fc43638aaf006a17146728cd3078216e43a4805f1c722ab4072882f01662aec727850d09ee1d9441b8ae70006278c3e589b90902043418782d905ce39e45bc81f1030e11740368abb156a039441b818708ba3b342d483171a3e0b9417b83f10d8e2abc01a85c519ca334c1e085b90e92017c71c8aad105e02cc727850d09ee1d94573800313c61f2c4dc84811cf22de428a8a4d17ca177c23885491a6e151c494849f136e0e2c3ef833d1d7604a44a281b080db2adc75e832716c62da4045897f171e22340aa806d01921a4a036c0831d9a2ad42d48e390006358c0ea84e107161f7c19e8edd1dbe0e7c26583a9024a01b428181ac830b2ac469a85ab0bea2f9447a849f156e3af40a884cb136e2d8c4bf838b02ae1f7c19e8ecd17520dec1dc40e58006278c3e58abb155e1d9455a834f0006278c3e58abb155e00d43b28aad156a13dc0c380e5155a02cc55d8035156a23c44778ae705360a6445a8639030a))) (q (ReplayFast.packedGroup 6 0x7045d581dd165a275c1ee821d04a609dc12f83f302e606d408b81a6808f001455e82ef17da2ab2002cabb001a2af40918065156a278c3aa86131562061c05487cb008e0c9c4bf83c902d20014417815702aa106447d87250d6610e45168b69171e113c0378421055604c44fe88c10fce174c2a981d704dd011e0918abd157600340328ab5155a1f2c2d48e4f156207c40258e390086278c6728cd305f217145e983ed0eaa184c0c38d3701522adc75d85df1bd231845ae80b50a1a011c22a8719083205ba023ce7914de2fcc14e829b0532242c45a8d1f008e1ee425882b7104a19c44e887910611011e3e589e30eaa2aec02380e9093617ac0a8887e808f293428a87cb0b52393c21080e5112a1f7c07b833d018e011a037c5eb0cb901965588b01156e177c22a8187051e026c08689e30eaa184c054834910ba242c556806f0f96038c1878a030262062c49c812f065a0cfc1a08523057e22d42e785250066114c0ee84bb01aa0194298880f0502248a097cbef0da60afc4928733029e294a091cab910e62ac455e8ab91576061c2348abd15722aec558818708ba0a6414d88b502822ad419985a9106e393c22683691c72010c6728cd305f217145e983ed001a1d543098ecf1a6e01c402583b3026e124c43f8ab71d761ff419282230bbe04bc6f48421155a07c468f8c6116ba02d4072850d0fbe048c14388790f62257411f833d09f639e446087ce82472ad407f84f50f0212b42a3872514561c3c25b81ab02462ff20b4cabb00e2055c0aa843a82832ac455d8ab9021904d6305895901a500365588abd001a18e4556409b88462af2006cabd1576055c0aa8439001a20f45564091956a20bc52685df0eca0652006cabd001a2ac431c8aac80e3050455d400d957a2aec0ab8155015210ec6b18ab1157602a40ed8cd305f2010c67285c517a6037c1f68b2f05ba003455a85a91c72393c2868abd02ae055421c89b9030e1acc76681e9026a34dc6f482f309920b8c3ef8091001a2ad44178d6315622aec05481db19a60be40218ce50b8a2f4c06f83ed165e0b742d48e390a1a055c55e818702aa1acc55c87cb1d9a10e457786171bfa04d428a85df013604c441d81691562010c55e8187015207a40ed85c519a6358c48f80b303c21914187819d03c60a0c2a1844500e21bca0b4ce5717120f4437a825d071a09141908a651d7628b45b48b83089d024655b8ebd145a022c0b483c9072e11142258d1f03ee3b741cf834b012107de37a825d071a09141908a651712395c0738b5d18c1003655d8d63156202a40ed800d0086050c630400d957a061c30b815702aa10e45778b01156e177c3de86b315721f2c098818b10ba242c6f481f71c7620bc210846f089e020c00686f283ef2aec5588abd030e2c0455b815702aa1acc021818b0152076c30b843915de177c55c87cb0262142c7278d6319ca334c17c85c517a60fb459780df05ba0b2c28a8ebb1d9a04d426481f71bfa20ec55880430152076c2e28cd31ac634dc67280b318c22d7468f85bc83ef1f7c72b839717120cda098c67f096226ac2d88bf1026107be3ef860106ad078669b8ce518be2d7468f85bc83bf2aec1e183db0bfd075e10e8b328363128c3d341ad850e15ac3b288888347228c31340a5814a1e920ccc7bf122904c6098863e832f0f9c0444195956a23a428d8ad4824b2af455d87550666184c093812515621a640c781c906020ff41da83b30e2a1ff41ba856b0811064e4f180c707bd049e55e8abb06662adc4bf815702aa072409340f58c262ae434c8777005203d2028c0510a4903d655c85f501e90616144828717ed05be45c826e822b045420d416986060f5c1dd416791f62b720a6ca6b105e010c47d80890236239c4f8818110d621a449f4147843a2ca20a1cd3719ca334c0398b5d09c1006e48f801b09cd04f63b285010bad04b60ab8493025901ae55a882f00d5026e55a8a4d0086334c17c8be115621714672805b142a2d746a58d4d0042317c389809b03e213dc4d187650c360a244c98886826b34dc68f879e800b010c3388ab1030e23ec55a882f0f960d14210844f1126239c2088aad0106295c53381f100ca17dc241867509761a0433e8413088e00144018b988237036c4178a6b0236278c47386d31732022421086e50db607e42ec8bf1084d04a620c8128825b0a2c29284bb090617bc19d412980862ab404d85f513c6046c5358ab70b42177c0148a4d0e32031c34e82b30b9a0a2428484ef01122634430861703a504761f88ce509ae0472092cabd06662f2208ec5c51639043655e81870bcd02f623c80bc81ef2ae47668515067903d63f58a04819f1d945d040bd83260742059c91f066a1002055caad15621c0428185f3062a214a039cb9519ca334c2e28b5d1639010e0218abc80db16a45a1404795763b342a5877b026d00562f589af0cf62482007cabd001e2abc55d8003002a0f24219821b064e1a4403680470bea09444f586f10a1e216c0ab81550eca0b041fe851b14460784553822d0be627fc1ae404780da2abc039894d001e005455d8327000610cc348841901560b043b289e30bea011c3e5821b0792216c4bf85ff0a36055c0aa83fd144613342f9837707f60d72055cabb064e2102039c00f16a62ab2036c00f15762ac400a83270792143c0ab8155154d) (q (ReplayFast.packedGroup 6 0x2adc0248abd000a2acc22a89e30c261d5435682c10b961f2c46c854f122e072c3b1864b0712088c31f83cd1451014620c8733101501260028ab308aa1a943f48b67097a060455e89e305fa2ab4160809d012e0b8c3e5890b167a203449c812b145612ec09787630a4624c401983b10091003655d8ab500a2287c5568ab9156a003455e833303be11343478431085a233446d8451013a23240718ac7156a2ae42f3800515662af4199861305fa1d540c0813b156e21bc22682c108121ecc3c0806100760282030c00515661d5455b861311d615ac3fe8af7111217fc144864b0f7e1d3a028c5111559003655d8abd156a0034021cb53155900a60ac8a651dba1014124400d800a2acc55c8ab50c2612f450e4005808601840028029156e2af40388abb001a2ab455e815702aa134a021c00d157a2ab40218abb10da05b443e4043955a2af40218071001a2af45568abb02ae05542694043957600342e18ab5000a018453580430bea02a455b85df107a01442698b3f02aa063c5a786a910fe11cc07a89ff150a1f440e787c301560a940fc87a10309018655d800d15720f8c03b8aad157a1d84269400d80c2003455d847710f901860028ab70b4221cc00640478bbe1d540e3400d8086001400689e30bea2af455d8a6b0f96011c34c87770c26166c3f586fb01fe054404d8ab712fe00340238abd15760014021877708d612ec292859b13c6184c3f58a6b0d3217d437d8aad0152055421d80db156a018404c80f48137166c4f186130eee1fac53586990bea1bec07f80f5018e2d2a023c043000a00346308aad008e339466982f90b8a2f4c5448b5d0476358c597809b1c720e2c7278ab50b521f7c0a586d106222af46fe80a91bd220ec05e87d100e2347c69a8ab71d7604a400f8515072e39e472b896512f60a7c16140bd800a29ac02189e30bea2aec054861702ae05545fc843b02ce20bc08d89df136a26ec1a288e703021e1444c835e813700343e5800514d6278c55e80a90692071420c809b0c2e184403889390fd22adc01482aa8137001455d80a906920714535804313c617d45fc814d00c21684063802906b20692006c09b001a2af455d8ab9066602f455a87550086184c0028abb015229bc5f98169053a0a6c14c890b156e22d450485df149a124c43f81c710ce1a2205ec09b157a02a41a4409b800a010c006859b0eaa184c3bb8abd15762ae4199809b15762af41478ab90666003402180050eee049c5568099026e02f42b18125129a04b205ec613157604f4002409b956a24dc06d812d013620bc06d859b0c262aec47d87770d320ccc0aa81c90d6610e43ff87f702ce098c14384b1156e106c111409b92fe124c55b80890bbe29340e3828881332aec054828f10ba0c3c071812705820ccc0ef87550c26001434c81c9038606fc21488450ac6057421885590ad62b1c4a08705150e2222006cabd000a02a40068ab5013205a45f28ab68133003455a8abb157a2ae419980050132185c4bf8be5156d026655d8005156a036c55e833301322aec55e8333000a2ad406d815702aa10e405e80a915760bcc171833303be00140218181140e10742218449155a0c1c3f681d503f207ac3eb82310136059a05ec0bd087a2934347820b156e00441ba8a20817b2aec55a8333000a02f427b893e813325fc43f8ab7149a033c0c080990179033e00280a903a211cc0f28189050d02f655d8ab5105e0014021866b05120a1c04483e713d2277444b8a21156e177c18687b90c761d9c2b58381058a1aac303409b832e17fa006c0bd157a0a3c55d8ab9066602a41d981df026e0f841e78aad01c6003421e868f08860364314400d95762af41478043000a039455c8333017a04dc4bf8ebb01aa0b045af809b1bfa339466985c5001a358c59785ab1a3e0be45e98bc91a6a1e7c50a8b811c9e13641cc82dd1d9e026406789891bd220ec32a835705220e5c6308b5d0b7a165458681b714ca1be412e838d048a0c840d8887881cb2aec55e8ab906660a3c55680bd01520ecc0ef813701c60f84072843d0d1e110c06c823081cb001455d8abd157202f414780d5027a04da06cc7ed03d6074a04dcabb000a2ae455e8333051e06045118a910862026c55640bd957a2ae405e80e5000a277c08080e901b2185c14780d501ee25241a340f7820203a400281ad127d039630b80bd1576001455e8ab906662f2414781570582318406a80e515760a3c1998a210436079c1e583750c11039675d80e50be6115c06740e59c9e00142d58d6315722aec55e8d1f0086339466982f90b8a2f4c1998bc91a6a1e7c50a8dfd16ba16f42ca8b23001a2cbc5c0823503de13641cc82dd05220e5c767898901ca21e433f8089112e0bb2072c6f504ba0e34122832114ca06dc6f48b0c81ab2aec1998ab7086628841e4821b157d02f655d8005157a2ae4199828f155a06045118a910862026e224828f157610a419980a903be038c31487ed08bd026600280a90fc602f2032c8f703e5011e6728cd316ba358c17c85c517a6347c260400d85f22f4c5448d1f0d8d00160028abd15762ac45178aac800b2aec0028abd001a0c9c4bf815702aa134c556400d85e6011c55a8ab1157a2aec0028099001a1d543098123030e02a455b85df149a2ab45bd81f1107a014414d829909a6148c45a818310fe) (ReplayFast.packedGroup 6 0x2b4c04480b717ea28242aa8528809700145598031001a00ac01d8047156e2d8c6728cd305f217145e98ebd051e2ad42d48e391c9e39e40258de91ac20fb459788c30a1a1644039cce519a60be42e28bd307da2cbc69b8c61028601cc5ae838b0fbe25ec03e8965013a395a01dc29905360a3c55d82f300760f4c1c48be700b202640548835049e0884051809f044a2fcc1fb80c107e9011e006828f156a293414e8abb000a2acc01886130eaa177c03b87770b36011c569892f17ea28241448287022a1ee203bc00d051e0a7455d80770792177c0028ab30eaa184c55a8a4d09ee23ac09a8421064a2bdc2b68956804b38e46f4846506da0af412e838d048a0c8415d83af0b4a347c0124077801a00ac727828f156a16a471c8de9000a2acc0258d610062339466982f90b8a2f4c1f68b2f1186143473c8ebb0b2200ce6728cd305f217145e983ed165e34dc6fe8de918c2050c0398b5d10760e2c3ef897b00661454157825d071a0914190829f12ca027472b40338fbe25ec767803314ca3b7403b402b800a029c01540a19566184c5c94077880a0182015c077001a00ac55b809995760c9c09f897e80ef028401580bd01562aec04c807681432ae401580590019025e19c8d37156237a41f6879f00a6132404b401b8166006c23185bc813b34dc6f48d1f01cd01e64b280a080b3137c55d403789ee11341b58a8f00f2087c29f8368805702ac05e802b155a1f2c47d809d1576016455b83270792278c558800d10920bcc16a829b05320b4c46288db12fe2034095801d097609b4070806301d613dc06180c5017e0efc2d382a3006d027605580050056106404dc8fb156614f457c87e70cf1016600280ab00f600ae05585a9157200ac55b8ebd1d9e37f46f480051ac22acc0188ce519a60be42e28bd307da2cbc51a804b118602f471c8d3718c2050c0398b5d10760e2c1258058812f01d43ef809a80b30e4c7278d1f0fbe039c1cb8e5700af1bd45c480968057003414c829b005500f65268ab30c2613dc03581210c2a29dc4e78791070900ce7678ab90fbe25ec53286f904ba0e34122832104ea3b7c419882b073a1312015c005156602ac05e8abb149a184c17980cf005600cc12683d500d500ae06780bd000a2acc0188abb15720ccc00681df05a62ac4556845105e602742ef844d0eaa184c136853f023e10940d380bb007a0f541e483cf165a232421f825301c21104015805900ad00f60028ab30eaa184c581803d15ee0242067c0bd015600344248a4d043a0dfa05ec28f001900660798018815700341478ab481532aec1a0852c80332d0c4bd83d100320a1414940a593c62ac42fa87770d3212d4052800995060022050c3d115d60af4030409b8b2225ec37a809794ca018612e806081270c7c049400d801a1444556400d800a00340538ab0812709941c6400d801a1444556400d801a2aea037c01d1621018619082450719010e4618b2f0b420fb2006caad107a2ab40028ab3006200340218061012601bc55e8327171e184c47d87cb105e278c46288db102e04ac27b868b0e5a08dc3918b9880fb0a7c174825d071a091419082751dba27ec415406f801a024c04e806f00c2278c04b80010fce11f425d8b6f00f9025e0028ab3001a024c30980610832183c48b800515661d5455e8327171e13dc3a2407d800a2acc3aa87cb105e2af419389e3171e2e3401486bf0a320aac16485eb0bb208242a3406f800a2acc018800d0126025c0308419156601f400087e711f6278c3e588170eaa184c004882f157a0c9c5c78071003a1afc1b0819905561fc45cc82870bd61764192806f14020e3c1308721161d01f65598613145601f204cc03b0e320014559845508320bcc137828d064e27545c64097801a0184002807a812700140068061156e01ee559871908aa10640b74077956e1c640028ab308aa20bc20c88fb05e609bc277831d0f960f4c01d8ab7149a278c3af824f01a608744fe8881084217ac04a80c70fe90186556883d15762ab403083d300762ae455e8333008600340028ab3105e23ec55588a710022e3c2ad85ff026e00041f383e100ee10ac2178213041e213c2a989f501261f341b3875502c2057c0b181ed040627f459e8aa506a606cc28e855880ef2adc55c8abd06660014559800d10021d543dd4029957a0ccc4538b8c80331f7c4bd8a6500521be472b825d123e0de400c8391048a0e6c190406195722af41998043001a20046308de9000a2acc0258d610062339466982f90b8a2f4c05383ed165e230c6fe8a351c7234dc68f879f0992050c41d824b16ba039c3aa85a9168601843dd8ebc80c316a47678ab9072e1eec55b83931c9e0c62021caad107a2aec0028ab3001a010c50f8ab70e32115420c816e80872aec0218ab7143d0126087811302b5010e55d8ab9157a00340028ab30eaa0ccc40087ba801b003441e8aac801b2aec00685111559003602188db000a2acc0218ab5001a2d4455e8a1f156e012447d87cb000a2acc4f1880d156e0bf430987550bbe1c7c3258061000a2acc556809d0f96278c38f81f900f623ec406865f0c962adc2ef87550c2604ac24880970832115449c82fd043a084402882150d7a05445c6886f0c7e1e0c01e824e80c30e24111863f079a18da021cabb156a2af40218061156a287a030cab5001a)))) (q (q (ReplayFast.packedGroup 6 0x16c3688d370b0616a471c8e791bd2131c03a859118c21194200806d12f6024e5b18e7900fa25947278e56811b2af40348027156a01bc0078ab300462ab4185806b0de23b34625831719a60f145138ce50782171411d827b1ac22cbc1cc80d7000603a407f816500b61b4469b85830b5238e473c85151bd2131c03a8c6108ca1004036897b07a20182035c613156a1d9455d800307aa0f243fe8ab70942177c22a840d150a103c10a826e804701a455a806f001e2acc30984f70eca000c556830b00d624bc3948adb012601a40138ab500de003c559806b157a2aec5208299155a0c2c4978adb146e000c39480790c2613dc0468ab7064e01c45b183bd068a10841df860d00c6087402e80230fb5024e33f8acf082901ae0138069156a38e4037800f157a2acc03c86f11d9a312c18b8cd3078a289c67283c10b8a08ec13d8d61165e0e6430984f70b5239e43b2800315a637a469b805b1186131c03a8c61012619fc22d84a311d60ad415688e308ca1a5475e8269082a23bc20085b70b221df418d806d1c9e01aa049c069156a16a4013806f001e358418b8cd3078a289c67283c10b8a08ec597827b07321d946f488c31c722acc3098ad300b6131c03a8aad06162af403c86f11d9a39e400184cb011a3af42c886f5012101ae37a806a812339e412e838d048a0c84532897b1c9e1f7a046c069004e2ad4037800f156601e430984f70eca000c22a8a4d01060c9433d8015102209a44e78bd9094a103406985b30f2227841a24083956a293455e82890842268c3d8829d146501e63098ab50eca2aec00183d507921ff419282b5156e12841448455149a10344d1406186ca1bd4030406f95e2003c5594069804e2af45a98aac804f0c5c66983c5144e1d9455e8abb0006003c5598d6116a229f45418027156a38e42d484f7014e23a441786230baa2bc46f48d371166037c50784a50a2e339459785c50c260f04461805b098e01d4034876515760f541e4832501222ada034c0690c262ad441783d911d213dc3b285df024229342908a2b0db2100c10285b280d32adc75e8b6304320f741f4802f15762adc1938ab518962ab4630846518ea256c59a8b3101f603f4138889b14ea2f54034402f957a1bc47668de9156a16a471c840100da00ec7278e56804f2ab400780a715762af45598ab100ee000c22a82c10c262a0c53e8b51004e13fc038806f07aa21ec49c802f015628ac00087c9119a0a3c05187f10682281a037cabb157a0ed419f834101450156001806f121219ec3e48466805f2acc309887b0eca126c111851b00061c7403c828901721eac1c2864d0c86286a013c00f1566000c55d8abd014e2ac403b84550c260b045418a7d16a202341ea83c90762088c43d867d1272009c0558215030228ac39985e717de1f2448480550fe1009e559800308aa2af455d82c10c2621ec49c82230cfa1d9428d80a715621c741a38079017217ec3d58a4310de09bc1c2802f13e6125414a84eb097e07e42bb8233010616fc5f78967004e14fa03cc7651566184c28d80030e3a088c33e887b124a031c3998a2b070a13ac0bc864d07d6290c03c802f092a095c2bb408d801e358418b8cd3078a289c0778b2f014e037c55d8abd15662ac403b8de91186184c0dc82c10eca146c69b8a8314fa2d4468f808d01d203fc278892901560604049833f0682028a049cde919a60f143cf8a150af616b4195849f0b2a393c1678abb0bfe37a42bd8abd0de23b3400180770a2a1d942d68bef013e3aec13384b2811b023455e8abb014e2ac403b8093067e0d040514093957a2aec16087651566184c28d80030e3a1bc42ff809307ce021c0c08a1b00de0a2408889950c86295c3b782ed0c7e00bc4e784a504d6116449188a304fe189c15389550abe1792055c4f115661d940888781020a1dbc52181a1005e15d2051c28f0c59027e7278de9000615f432a83570076395c48f8e3b105e05aa049cabb0bfe2fbc043806e811b2af455d86f1014e2ac403b8ab30c26000c22a82c10eca0cb44928b850bfe0f9c04681810222024c55e808900ed024e23f887b094a1ccc49c892309d609fc1f5830500f32acc30982230d021dbc3b2851b000601e41a38b75034609aa046cabb157a029c558807700062e14492832d1566184c22a82c117de022443d80790e6624e410a4089800624ec0bc86150e6501e63b28ab30c26146c001822310f60d1c1c287c30c86190203bcabb156e0c9c1e48071043610cc1aa8063011901be272800280d725ec53283211cae284404940578daa2aca025cd610b2a07fc56b404783fa0ca201ecab706b6051c1a9403b872e015a015c5ad0ca9006e09f83c6801b34dc6fe879f02fe20ec00d4005957a0014006802b014e0e8c556400d957600340158aad047202a42694031898e00ea006c03115620014559875500562ab41d18ab7001a2aec1e4832700de01c401e8ab516c6212430982f309a6018c023800d00562ab41d182d305aa001455987550a7a128c1398a7f1781011e27b88e904ce0efc1b7873e807b0c4c03183fc807720ec3ef891f12f6395c03c4031800a2acc0158aad0746184c0188a4d00760a3c006403b8a7a01ac4e8803c806300341478ab480572aec0068005156600c4015829d051e2ad401d80470c261d5455b83c9116e012c34c87770b36) (q (ReplayFast.packedGroup 6 0x3b441d838b05220054074850b18c20fbc2bf802100763b342f381810155005655b8ab300061d9455d8abd0582184c28d80a7156200244f188fb0f961c7401180150666031c2f38181153a044453e876f0cbe192c42888890446295c25283cd176e0ac446d8ae4802b000c008841915662adc22a8939014e2ac455e828f00321f9c00a4023800600444f1841911f61f2c5cf880d11b62be2010ce4f1cad0066001871d156611544f187cb15760e14515826f0cbe13ac50681510811005600189e3124a1d0c0e640138006004420c8ab308aa24e43b28abb157a0b04309851b014e2ac44f18007173e032c00980031566184c55e801113c610643e58abb173e0e14331864f02a214ac111401394560c12003cabb000e004c0c085e680272aec3338119000d0046008800f1565004655e8abb002a2adc0088a410036005475e80131cf22af40118abb156e393c0108e39156a16a401683f1062e003c6b0810901be1714672817b19a60f0411d836300b61b4428685911a6e2ac4556830b002224bc16d82f118c237a455d85411d9a2d8c1ee830b008e39e462584c70fbe25ec0498a6508020ba4232809101f23b72008c75700422aec55e8013156a005455b8aad079213dc5b180190152006c02e82130166004200ccabb157a004c00a8ab70a823b340108ab5005a003c6b08c4b07e2339401187570c2626f41f68b2f062e037c69b8c61155a393c75e85a91c7239e466981430b8a1b446f4850d098e16443ef897b14ca024c174840101220e9c232401595762af40098021000611540138ab5149a13dc3ab8015113e00641e980a9155a0174185833f053217fc05b8a32803300846f48c4b156a2af40098af119ca002c0078d61091e0c5c1f887570046000c22a80270b961a640cf8b2f1186005407f80e90b0634dc2d48e391cf2334c2e283c100b62ab463084c70616119403a806b0afa1bc47668e4f0031009e520829d155a0c2c207401580422ad455e8013001e008c27b8757002a02a4556805d00020a6457c84a108c100563ab8021156a2af4009800f00462934001845509ee2ab4475861309da009c185846d1346020c3be82870b660052010cabd00262d4c55640138026008427882a1157a2aec55a889f11d220bc0ec8a770ed61484252843d043a2adc193890480272af400980691559004e0098aad01ba2af2009cc4b062e334c1e28a2704f600846f48d61091e03a406b850b01fe160c0118abd157616b4001828f05d600ac29e8021007e008c55e8013005e199c30981a88057339455680570b1a171407783c112e6060425e8ab11a6e0d8c02d807714d2318405880ad1d9a010c232857b0a2a3aec291857d0056281c148809e807f211c10a402f8a7a008c55e803f11822ab40a9802e807f0084278853d00462af40648aad005f042c00080a28043312c02a8abd0c560fc418b802300de003c2c68d6101be33941f68b2f1bd2230c3ab8ab509ee0dcc55d803f156e08641938ebd1a6e000c29e88e911c6132c2d48e3907a60ed4046810100422ab46308e4f1662143408e8a15098e00bc68f804a807f008c037800f0b1a2ac402b86a50eae14f455a85d500aa13dc1b981d9105e23a455d83d302422934117861f008a00fc531846d054609dc16681f905a20132037c055157a01a455640558046015455a83d9001e026a02acabd00aa03745564055957a14f43ab80230c2626f45588a9d00062aec160851b155a015c35186a500ee179c38e805515760cfc1a080a280ab2fbc02a8733011221ea011c023001e2aca011c023157a02a4043806f14820a6402e8aac80df01bc55e8023010e2aec054875709e20f4c04c806f157a008c043808f156a227c55d80a90eae13c41e98a4d155a0174185833f05320b8405b856081332adc5b18099155a0174109801104b600fa05bc21d007e096c304408f96a62ab2043c06f16a21d5c2788003118a233446b8575035e05dc237406f80de2ad427b8023157a003c5598757010e2adc0478aad016e2d4447488e2816f026452080b6811f023c0378023157a003c5598abb010e2adc04c8a4116c61d5c0548ab509ee0f4c556805d04260044059c25b007d023e0378023157a18ac0078ab31576021c55b83c70bb62ac41938bbd0c261d5c55a8b5111d220bc2ea808d0202022e55d800f15661d5c55a84f70132022c58a8723011d023655a882f11d213dc55d83d302c20efa043c06f00462af40078ab30eae02a455a84f7000611540468087155a01740008299117602da043c023157a27dc55d83d30166021c4f780cd153d021e0378023157a18ac0078ab5156602cc3c985dd00060234526875709ee2aec1e98aad010e0cb449283b5177a04fc230854714a6040c47940b795460bfc471405d95762a2c02e813f1525021e4fb8abb01520f4c54f8087177a0edc19f813f151502ce037808d01060c2c556408d956a29340118abd001e2acc3ab89f709ee2aec1e9800316a223a441785d514ee29f45418045045e238c1bf8323048e22742f5803f0d0a09fc49087070b3a276c0c8893d055101be5568023157a01a655d80a9051e0bac051833f07f21582013c29d081a12842304023957a023455b8ebd00d2009c55a806f001e2acc0118c4b062e334c1e28a2719ca0f042e2823b04f63584597839901ae000c07480ff02ca) (ReplayFast.packedGroup 6 0x2e3c00d80728003347c5598d61001a33941f880110006278c0048539000e393c7668013156a16a471c8e790f9622ec2068001124a085c75e812b12da025a000c009156622ec0008013156a14e42068ab11576001c6b0800d19ca0fc400c8071064e004400189e30eae3b3455684f71c72265c3e5801f003605141ca8ae7171e1afc20384810d16080414440198016004400189e3001214e429a80071d9a004c55a84f70b5238e46fe8ab71d76145439985a1153e11546f483ed1176103459784ad00be28d444f85510031003655d800d064e165a006c009156614e45568013156a13dc4cb8abb00062adc5268455117610342568487010a227c0068ae714e6013c59f4013957a00244cb800706910026004800f1565002655e801d00260024007875715760ccc3098ad315620c5c1f8819f1a6e358455a8e390022000c6f4802100462d8c1bd80270006007455d802316c60df45568009001e1d5c199861315a62ac42268ab509ee29342ef869f06e2069c4d1861b100201642a381330e1d009e75e802700b2157401440279a6e0fc40038d1f0f3e16a4672800b062e067c597805f00ea39e42c88cd30782001c5b185a91cf2004404e806d12f601f44b28e4f1cad008e00e8009001e1d5c55d83330c262b4c5588ab509ee2adc526802300b2200430d402380122ad4009800f0eae001c3098ad315622adc2d48ce500160c5c1f8819f00223584597805f1c7237a469b802100ea39e475d85911c9e00ca00ec023003a2ac2011c00f0eae184c569401d8022002471c8013001e35847668aad156a13dc3ab8de90c262b4c69b831707e2067c0108ce500162cbc02f801d0006278c55d80070f96008c193801b05ea2e3c551817d0e8a0bfc25086310bca103451584370b02083454640238b52000c55b8ebb0a2a0062010cdfd165e28d46258b5b09922fac08e8c60803339e403a8ad90031007676680090026003c6b08ab51c721d5c3098ad3003a007e2d480111bfa0fc4672817b19a60f042e2823b1bd2002c24780b5165e016c1c58075107634dc63083ef00da001c73c897b07a22d8c001801f0a2a018200fcebd1c9e01ca00ec009156a16a400983f119ca05ec66983c10b8a08ec3ab8de9001e184c5698d610016123c05a8e39165e016c1c580751d9a000c0038e79156e3aec28a85910dea006673c825d071a09141908a6512f6393c3ef40139576004c0dd86130666002455a8757000628e41958ab707aa293406385df026621ec2fd8499150a260c51584db09aa09ba009c013115e2ada009c0110b422ac400189e300122ad427b8abb000e1d5c3e5801306a229cc48d80a9153e0cfc0ba8171155a04e42e484390a4614fc01a8ac315ce020420b890b0b8e01040bb822a802700442d08d37001237a455a8e391bfa312c18b8cd311d61b0c0fd819f12520034074858318c201fc17d83a1146a003c0088dfd062e16840cf8de909561b3405a800714723aec69b8ab10006145476685a91cf235843db80750b221bd412e838d048a0c84532897b1c9e1f7a006c8eb0006278c03c828917b60caa004c00716a62ab2003c0070a7a003c5594007957a006455d800d156e0f241938003000e2ad441788e909ee1d5c47188af00e22d8c0078aad003a0284004836b007a004c55d8ab7064e0f240038ab509ee20bc474800306d600f41bb837d15620a8c0338437034e2e3c0c08036802705840094009801a2adc0018007156a23a42e38011083220bc55d88af001e026c19380a1156201c427b875711c6184c4f18ecd001202340748101011500260088dfd000e2ad4474800d156e22bc0078d6107e2339405083ed165e37a451a800b00be38e466983c101da0e2c41d824b000600242e38419013629f40788d371d7a16a468f801f00da00ec7278e568033003c559401380c60122006c00d001e2aca006c007156a20bc52681210022000c20c8a2b0909001e003853d001e2aca003cabd001e004400189e315661d5c556802d00ee001c559801300061154006894d0b422fa40008026801b0044003802315661d5c00189e308aa02bc20c89391576004c3e5800d051a034410a86a5005605445c6829500310036008800715661d5c00189e308aa02bc20c8aad1ac22aec00983d311f61f2c358873300a209bc24882eb1bd2191c10e87ad007238ec1638d1f1896339400583f107da0044597805f1a6e1e7c26480750002318400189e300262aec0138ecd153e160c26b800d0afe008475d8327143e0a5c5c6402180061454010803a805b2ac44e58ad30b1a187453e80af0d620292015c6570cbe04ea013cabb0bce06342ad402395661d5c008800313c6115405784191272002400988fb0f962aec40685b1173e072c57c8a2b09d6085453e88bf091615d42528257121a1f04144866f0d0a290c0fa400795661d5c008800313c61f2c0118ab30eae004400189e30832004c3e58abb115e2adc22a8939015e001c5cf81cb14e628ac10a81510cb2198c09d40239562272c569861d0cb6072a009c0130a7a003c5594013801e029c5588003157a00440098e3b00f601da009c0a715622aec5808012802b2624285803080270c5c66983c5144e09ec07780111ac22cbc02f87651576000c55e82c11566184c28d80a71a6e2ac400485c51bfa2adc75d85151bd228d40098ce50782))) (q (q (ReplayFast.packedGroup 4 0x5414e805919a6050c24f85c507160eac3ef83ad12f6395c1e8896500fa3af452685871346009439083450b05005600180011576001c00889e300121d5c1998013156a13dc4cb87cb072a2b9c48584810029006600485390002004c55a84f7132e000c55b80c7149a115445d840d010a12b43d68ae7012a0164083400d9576000419983e50b2e003200ac009132e004c55a800715ce2ab455185390eae000427b8801171e1cb45bc8692801b002429c800100262ad40018ab7018e29342ef8bb70bf62a144c188bb1456066a000cabd001e2acc55d80071ac2003467283f100320f24193862102f6004400189e30012265c7278ecd00262ad42d48e391cf21f2c6fe8d1f0d8e014c597850d0002242c1ca8a370036334c2e283c10b720d3400e8a6b0bea1ddc12087eb029218944b78de9002900760098ab51c72007a000c013156a16a400480071576393c71c800d19ca05ec1f88d1f0d8e00446b080530a1a2cbc559801907920c9c310800313c614e429a8ecd1cf21f2c6fe80010b5629ac2fa877711ea1fac31286410cea132c103824313120a740de8b6d171e37a469a8bb9006100060098ab50b52001c55d8e4f1c720034672817b07e2347c36380111ac2014c2868ab300322d8c19380030eae13dc73c8ab10002115475e85910e8a) (ReplayFast.packedGroup 2 0x292c26140018006000400c8abb16c60ddc1b583c90666003430989e300121d5c0098ab509ee265c573868f002a10f44038193084210d2005cd1f156600640038b6300262ad42d480091c9e38e4625800d19ca002c0bd800307e2000419780111ac22cbc02f850d0726184c4f18c610eae13dc73c8ab11a6e)) (q (ReplayFast.packedGroup 1 0x1c00686130006278c3ab8009132e2ab40098ab509ee1f2c0058a6b0d3217d43bb87eb0cea000414e82410292125c5cc8681002e10842038065120e) (ReplayFast.packedGroup 0 0x155e001455e800f1566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400008090000000a0006000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400008090000000a0006000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400008090000000a0006000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 157, 158, 173, 175, 204, 207, 215, 234, 242] 0x40400008090000000a0006000000004000000084024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
