import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c678c7)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe65c5388)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcbd9031e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x13224444809) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf4de2258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12589a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11a804)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x107607262)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a432849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc4581300)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d877) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61d439853) (leaf 0x146685508))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x111e1c436)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac738e3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21d439855) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b43582d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122814)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15623c45883) (leaf 0x151872))) (.fork (.fork (leaf 0x108153) (leaf 0x103e003fe)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xd219c32829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3983b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x114a27)) (.fork (leaf 0x1021c43786d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb7d68236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432835) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf0dda256)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10a60d418)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c841) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfedf63ea)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe619431823) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xca18c22825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1922a444809) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5)) (.fork (leaf 0x1021e434839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12d8aa)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdc5b124a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x16e2644b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb5d64234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x149862))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeedd63aa)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xda1942682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x620bc1682b)) (.fork (leaf 0x11518f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a432829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc658523e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f879) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12f82e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f897)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x113e2043e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xd219422825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeb5cf252)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd1d9c244)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44888d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x105e04262)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfadee25c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145683504))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc32863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x2bb))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x110e1a432)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d639c718a3)) (.fork (leaf 0xee19c23827) (leaf 0x125643484))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb9d6c236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12c828)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x142854))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x16626c49883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3182b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x18622c41803) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x128820)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17e2ec5b8b3)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c668cb)) (leaf 0x340380600a113c27048020))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c7250)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ac3184b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x121892)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e43b859) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf5de4258)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10c159) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf21d42a835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee5d5254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde19c17827)) (.fork (leaf 0x10d18f) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1d21e434865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3b85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x1448d8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12789e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11361f26a)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1d439855) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1318b2)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5702e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e82c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021c436851) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd219c32863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb8d6a236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf1ddc256)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13625449883) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ae0e41a)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61b43582b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x12622c41803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f73ec)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3ac728e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b435865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13623445883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21a433865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf7de825a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x10716f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb6d66234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0xea1942a835) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16224447889) (leaf 0x154878))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61b435863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc758723e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x2022043c871) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfe5f525e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x116a2b)) (.fork (leaf 0x1ca1a432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb2d5e2ba)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd259d338)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x10e18d) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106605262)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc357f2fc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x1021f43d86d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1d439853) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11161b434)) (leaf 0x10e1d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf3de0258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2644a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcad8e240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18624c41803) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe5dc4250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3946a8c5)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd219431825) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc6250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61ec35863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121812)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15224444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdb5af24a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1aa25449815) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ca19422825) (leaf 0x139842))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb4561234)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf21d432835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123896)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1328b4)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c63867)) (.fork (leaf 0xf21a432829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4d82302)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x610a212422843084)) (.fork (leaf 0x1021fc3d86f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x144858))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1358ba)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x122894)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10c153) (leaf 0x131832)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21a433865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x5602c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf95eb25a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1161ef)) (.fork (leaf 0x1021c436869) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8569236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10ea1b)) (.fork (leaf 0xf21dc39867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf15db256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x124898)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x720dc1a833)) (.fork (leaf 0x12e25449883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ae0e264)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc8589310)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x20220430841) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f725e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678cb)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xce595242)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x85)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf75e725a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb6565234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d42a835) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12b826)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x12223c46889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c638a7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043e879) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12f8ae)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c5b897)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11462126a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c336)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0d416825)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x105e04406)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc357f23c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x6a054)) (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef25c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61dc3a873) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x110197) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11161b268)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 27 6 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ce1dc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12c8a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd95ab248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10c611266)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d61bc35863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xca58d240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19222424809)) (.fork (leaf 0x14624c41803) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1288a0)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668cb)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x19226444809) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239471865)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c470881)) (.fork (leaf 0x1021e434859) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12d82a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb5563234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xee5d53a8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xee19c1b827)) (.fork (leaf 0x11018f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d21a432849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f88e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439853) (leaf 0x148689288))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3345688d)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x113e2026a)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb155b2b4)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeadce252)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd159b244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0x105603262)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d239c718c7)) (.fork (leaf 0xe21a433829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e88c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12e8ac)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021c436831) (leaf 0x145683286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110e1a268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb956b236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8ed)) (.fork (leaf 0xf21dc33837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf25dd256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x1de1bc35867) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13625c49883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x133836)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf61bc35863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x120890)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x14622c41803) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xffdf825e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14585a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13683c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf21d439865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1298a2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3ac7186b)) (.fork (leaf 0xe21b43584d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcf597242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x103e00260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da39462865)) (.fork (leaf 0xd219c32849) (leaf 0x13c848))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x87)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf85e925a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1101ef)) (.fork (leaf 0x108a0f) (leaf 0x143856))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11b806)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ea1d432855) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1a224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xf61b43584b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c861) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfedf625e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee39c5b8a7)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x114e2226a)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb355f2bc)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15a29416825)) (.fork (leaf 0x10f18d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x106e06262)) (leaf 0x1ea3746a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21c434865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc3d802fe)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf025c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b924c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644b889) (leaf 0x63e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x111e1c268)) (leaf 0x1141d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf45e1258)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x12581a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10ce12422)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e61cc29833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c678c7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11762744c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec1b244d792aa12ec21d44d59aae114c6ac44d39b3a14bc6cf44d18e521ee2267cdad055e36ba266c6850d06098a265c8090f7d13060fc827c8387070c4aa44bf8e5a257225ec911123225aa25cc42b138e10b225bc95f03ce146c28444ad90121fc2251c95906ce27241b1436786ce2562046c08d12ad127e1588286893314144af448986220c3412d4485884e10bc051844f04cd12064aa8149096a0b5a189c315062511fe0a4843c88f7257c33a847991fa239a23bc957027a0922238c951051e01d4069446f8ca2195c209446d851e07b4141445b83c20a1a22cc7270f710a0614389bb0501115e3df8a030f79115648d87b8887706f44aa443991ee22e449d443792a2020414780d2886320f441f826288371e1c3c282688833246c4af44179006202c4b544138f8e104a20ac7fb0fea25aa209c7cb04d10c4e189825a881f255c29e83dd811608fa1edc103020a099a1e5c9bd0d290f16045895687871df44ac43bf87160e2412d43b787b21fb21d1c36d06e6099a1cfcdcf1bbd0bee17d8c2e873b0bec616439b85f630aa1c9c2fb185103c60788b44872303c45a1438f81e22d021c6c0f1167d0de60788b3c85830b0459b435d85822cd21adc2c116650d661608b3086a30b0459742c385862c6219cc2c3162d0cde1618b14866b0b0c589433385862c42198c2f715750cbe17b8ab8865b0bdc55b432b85ee2ad2194c2c915310b3e1678a88864f0b3c54342d385a629ea17cc2d314f10b1653582f9058a2972192c2f914b10c864a58714862f253c2d14309929e1682183c94b0b350c163948874860720243f4430192a200f406742ff84e217042dd42fd98821cb462142fb9846000461242d783722552166c8c512aa0b2e0268958858f2104421826280af0cf402b834485872c341398b0e85832cac596814b92aa052c4ab42bf9636267c58e42bd968e2d240d9c18112a903c659c827b1675037e06f8ae48017002c57a8ae50366002c17482f715ea03c45558abb159a002c57b8ad515bd06ce55f8997158103c65728aa1131e2a8a005c2fb01e20bdc55e82e9155e0b5c54f82cf151e06cc15f82c105860b1c15e800b1bba376c50f400b801628b215ec2bd14750b1e1658a4485870b1c52942c18586298a15fc2bf14e506ce1668a8081e30bdc17482c9059e0b4c5688ad3157e2b0455d8aab155a2a8454d8a8914f603c416282c114b6297452b8a4b03662922078ca6b01e2299217dcad515c50be617c8a4704d6292217cc2c114950bde558827515650ba616482d715390b2617482f705920b141608a6d14de299c52d8a5d14ae292c0d88a4885ef0b4c53e42e9859e2a2a16bc2d705a60b3453f42d7859e2a32169ca75000629da167ca8304e22a12166c2bf059229c215fc2c3057e2982161c2c705862942163c2cb058e290a165c2cb059a376c6ec8a1c859b002c51542cb857a28e2164c2bf058a297a15fc2c3057e293a161c2c705862902163c2c7059237646eb8a1a8593002c51442c7857a28da162c2bf0582293215fc2c3057e28fa161c2c3058a375c6ea8a18858b002c51342c3857a28d2160c2bf147a0b041618dd31ba22852161c00b14450b0615e8a30857f0afc1608dd51ba6285a160c00b14490afe51982bd929a28ba005c9491441002600489e500150ace00489e300150abe00489e100150a9600489df00150a5e00489d30015001e00489c100150016002897b000d09ee0028979000d09d60028977000d000e0028975000d00060008973000509ce0008971000509c6000896f000509ae000896d000509a64a7894b12cd099e4a6894912c9098e4a5894f12c5096e4a4894d12c108f646c800a8477208400542378e72001a11ac737000d08c63998006845f18bc003422d8c56001a10fc629000d08762ef8006843716dc001420d8b5e001a103c5ad000d08162d5800683f7164c00141d18b22000a0dac58f000506ce2c680028363162c00141af800e162400241ab800e161c002419b800e1614002418f800e160c0024171800e16040024163800615fc0004161800615f4000415f800615ec000415d800615e4000415b800615dc0004159800615d400041578aca00220aac54b0011054e2a4800882a3151c004414f8a8a00220a6c4d30011051e1ee800882770f6c004413986120012093c307000904861828004823b0c0c002411b8602001208cc2ff0009043e17e8004821b0bec002410185f20012079c2f7000903be167800081db0b3400040eb85960002074c2c90001039e163800081c70b0400440dd857e002205fc161000902f60af8004814b057400240a382b60012050c1590009027e0ab8004813b0554002409b82a6001204cc1510009025e0a78004812b046c000409382320002048c0a50009023e0518004810b02840024073813e0012037c09d000901ae04d800480d302640024067812e0012031c09500090186049800480bf01ac000405d80ce000202dc0630009016602f800480af0174002405580b60012029c0590009014602b800480530154002402780a60012012c0510009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x174c60e432587260c9415d8c0c864b174c60d42fd85fa0e3c1698b2306b50bf615e8b4e85f30be41c68359066a2c8217cc2bd169906e619581b905fa0c9c17c83250ba91a3e01e89508b5b341c68285ad1a0a0f3c68345ad8ffa256a1ecc3d910322562168c001068a015c2d682d08a7f14f429f85ab12b9047e139817b0286047a346c28d026608a2345c0010e4a1c1a344c27100ea01b22ebc8fb120223f42eb842e8d0309c4054808b00d916c62d8895e8b27255c09e85928cff000416d83e505a119f61398179028a047a33dc91b12ba248423f89568cf3229c45f889c8ce70c3c181895888b70a3c22d466b8be219bc17f466980b200a407f46678fd627b43f8450b84fe26ac141450592be142c4dd85048a8b151407e40a784ea029a284c50912bd1406280895e887b10f44ae464d8c9a254a1d3c3a712b5199600087068cc721ec4ae46618ef225622afc2b30abd034e06989508cb70004168464b8f022562324c77f12b1191e3bd895887bf09cc08f43a5874a256a1d4c3a912b50eae1d5895a875f0ebc4ad4297852e0f7a1d6c3ad12b51916138806c819b03344a840d781ae2542067c0cf12a10346068895081ab03544a8464384d600aa0dfc1bf12a90c2e002830a89b310fc4ae4447888e2572222c44512b9110e221895c854b0a9426c41bb837625520d0c1a112a501960018064832f065c4a9419d833a254a0cfc19f12a5182613986088487090c4ab4245848a255a120c24112ad091e123895686c30d844ac463b8c92254a31ac64b12a518c632289528c5f0acc49d436986d225621afc35f12b118b6475895e8c5723944af45bb91da257a2b3c8e912bd140e473895e866f140c4af432d84e216ea004c0090acd0b4e19b82d316062bec57c810b12a10b4e196895115aa2b641698abf015e2b02314c1e1055a0a222bccce30af233920ccc19912a5189e18c831b04b5189632e841288ab1ca422a462392aa05ec0a182d68c430fb412d461d801215642b345d58baa29a2269c4d31b4518662698da0865b0cb457742fd85fa2a520dcc1b91549183e45f889e891f0944127826705c2123c1a24607844e268411546059afa231c6bf45ff826202fc1144375992a0dd464b45fd99c61f3467245f7867a046419f45e5800a099a15dcc090576301a2f1cbdd17822ee22f0cc950f12325a2efc951019e264406645dd829211122edc34512fe0d022ecc2e5074d175e172895a8b2b255c12381bd088a019c2d04441915a22620e0c1c112a90dee172852d084d0d963e487c512d50cbe170844f08550ca64a880d712fe034a17bc2e50a32109a174c4bb02d6122a164c6350c76098a15dc2bb12a9080e101820104b50b0e1dd87cd12b50b061b28958857f18f431f826281e30fa424a842681bf11044ae40db84d6165205ccc9506f6325a005c2bf0bae03c416082cf16520b0c197832900160b2417482f716122be45858abf15aa036c55f8af9152202e44a840db95322ab406f8abf15f2036c55040df95762aa455c8acf15be037c578432986522b2456a8adc865f2b541978adf15e6002c58545d7857a2d4a15fcb6716ca175c5aa82bf16ad175e1678b2506ba0e4419cc2bd16a10b3e19c85d7065a2bcc167832f15c1175e583832d15da2b945828afb13322be2196c2cf15aa2b72169c2c515890b3e162832915950b1619685d70bb20b3c16985d50589176617e8a968baf06e455345d594ca013c53345d3982a001c60b45cf989e001462845cd9a26203c688451d9ae612ac6ba44d389a6367c28e8d9c89a7134c4af45c99b7e0acc6e043319b8e00246e4432f86522b3c19881b905d22aaa194c32f0b920bf419445c983722aa217eca9112a2020c549423f847e310c62082fd05ea257211fc95918821cac62141bd847e255a0dccaa1011a2a8a04cc955037202640de45c784d209d4133445f9aae117c6ac45c5915a22722e1c3870702099a2dfc8e512bd092612489568a0f141c4af44a392b20e8c1338043094516f64af891b106a23922dcc82d105e098a2dbc64712a516d6024835e891f0934127825304ce0df424789688b67078c0f2825a8b5f0d1402b842f084e049c2d745b191f2209447645af8146099a2d6c10104cd16ae39487c08b5300ec4a945a387b6099c01b80d88a4b14941298226891f123c1bf8344809f013c4aa45a1889e1144133459d816202cc12d449b88020ffc12d44918922126c4b44155800a05540a9830a8b371e9c4ad4593849e091a2c8c25104cd163e04080ce8b1b355c4418d588b171f5c3ec82688b130e8c1b34225844a2624114458788a204bc21645858562160e0b382808b03111c4d284408aff17c43f4457d99721e5465d457b8cb2197c4b544d39b3a367c26988ff12b515e63ea87d104d115de42088988aeb268c0df4573907220dc131436386c625622b8cb83173115be5e68255179d15b648d856b8e4e15a63e089e90f7512de1f484b688cb11944b4456592aa070c4d2843a8ac721dc50088788ac30ac407f455d8c66184c304454d9b0e0a946c4454b855a03fa260c2ab0981152615a80fe8a8f203422b4545931a03e2299ccb7199514a668e82971a3d13c66d484f08a470ac407c451793a21422286c95909760d8a267c4cf1b6513c62678db0845b254c323822d0c89139631c889e89a3246c26844e192b2)) (q (ReplayFast.packedGroup 6 0xa1a3e2c95906ea328a32ccb7d0eee19644a947c386ea327a3d8c4cf0d2a13c43d847b58a3607b4112475391661d4a3d9c4bb09921ebe45588a08d3702044a8400b8c0a1a6c3d98b690e961ebc00547b385fa002a3a5c77716a91a3e69483fd1a55181658d813516390e7e302895d0e9625520dcc1b90d1e0e7a3d8cdbd06611ebe16982ce807f12cc21e402d807e00b432144c5898a12d444d47ad82fe060444c4747815a1d1a3d5c4c5096a22823d4cafb02162be205ac0b50fd51e9e2f485ed04c508d6024802e846308d411887c0805f00bc32147a5896a122a3d1c2f10cb51e7e09c83c104cd0dde1bb82668e3b022c036448d891a25a211bc2ab0e3908763dc82370f820874134479b811a06f23c4cd5f1ac213546a28d4a8f0f02043b647859a96356a3c1cb7d03ba2dfa3c0cb6b0b8d1dfe293855e858b2b54162477d993e1dee6398c888ef32df432a8b7e80a7034c02980ce8eef2df40e78b7e8e9f1d3c4ac40df92ba037c4e484448ee31f2c2e587bc8edf34e46a5476d8266088a2c5cce30b1633923b3c8b3113107de262895483eb07d40fb825a83d707a40f5825a8c8f022405343c392b2191c4ff83c28ec701040dd475f9236150c4ae4749889a1d223aec7c1043a1ee2145c293051625a2305c60b0c11076e0ed82a48eb70ac407a475999b633ba3abcc3105ce30ca38ec17f04f90bce179865a846f256438e87c1046e192a3aac8a7116225aa3a9c2c911311d4669e8d4f1abd1d3e39488c50c951d3616182668e9735f42628d7e8e93112c4b44747852216123a2c7230e1620b4332473f8e7e25723a1cbab17811d0610e853f12ad1cfe22584af08891cf620982690e3a1f0239dc95f03da1ce628f83368e6f125c17447358ba20cb2151c28b05460a02150c28b05420a0a399c49d00760cf2398c24313460912297c5190a5d158e2b1895c8e5f0aac14446378c6e18cc131472d8b2e036a392c3e707ca096a1fec84512be0ff441d895c8e3f0cfc4e283428e37256c2e0890d12b61c4c21c4719904e20a413147178e161992388c8270e2115d602a805901a910ee4aa8575087514be29785028e2b18e445688a28e231c34345462187d618822c7c9510532163a153c2a7056e25a203cc95b0a3e01e41d3470f83fe07f412d470792a20a6403a80ce8e0b00cc37c470385ba196a380c14307bd0fee1fd83f904b51bfe4a984a90266065e0cb89a903311bf60e381cb04cd1bee04083a68df30b94254833c8b0316044ae44418c72110237bc95f11f220ac28146f58062060c32146f3906220cc13146f190621bbe3918664879f1ff41e7895a8ddb1ff43fc8951093a00ec19f443992b61fe42cd42b38ffe0acc37384388dd7254406b898b01a11ba603e80d28dc734dc6a646e19a6e35221adcd2d1a120d6a36fcce719f11b7665f8cd88db332fc66946d7993632ba366cc6f19090c966378c8a85f70c9417d46cb97a62f9a364cbd317d90de61bc8bbc8bab2e9c5de45d3974e2f0a1a8c351173109ae1358b748b9f2d6c5ba45c984d62dba2e3cb5b16dd169e2ae85d517a915761bc85d3177d0de61bc85cf17510de61a885c917350d4615e837917090af6135835116e109ae19982bd16b900ae007800d04d60124244802a80db09c4058807703ee01b21c3c3870f161e341c085c68a9b09cc41986830ab91476468871a89a724d42d342f9926622f2162c2c515d20be42a68b0086670b14199851d15d50e761ce84d28d271a4c2694697873a1a5a361c6930d2d1b066a98d648d7f35546b146bd9aa6358a35dcd331a851ae66998d408d6f34041c746b599c233d2359ccdf19e91ac66708cf28d5f337c67946ad996e3332355cc91194d1aa66498ca68d4f324c65446a5847e31ea15dcbf305751a8e5fa82ba8d432f245ef469f97962f8234ecba11765002e0058b908d37002c5c742c58d360b14563469b95862b6a198cdb706610e466da833086bb36dc6dd43399b6a36ea167c2cf16f10bf61678b7680170b3c0058b7a85a70bf45af42cf8d360ce41c8835d05a60b3c593469b85fa2d8a34cc2fd16c10cc66dc8330899f36ac26744d39b36134a34bcd9909a518666cb86188d2b365430c439d9ae20e72349cd6f07390e6e6b6839a8b9b35ac1cd43939ad20e4a1c7cd0f071d0e36686838c8a53342c29485cd1a2d14a62948d22847f30fc11f4359987a0d6219acc3b06690bee61b82fa8577301415d432b98060caa193cc01064d0c965fe83248bab2eec2e9cba50b9f2e5c2e4cb8106f32db41a8c2bd16b10cce57f82f8857b153415e837906a22c7c57e8332857b0af45a5454d95ce14765618ad68373295c0dc439f94aa06e2198c39f066217246e24331866237321cfc39f0a3a17246e1451d8662372a1cec39d1b0a14746bd439d8a9a363a1cdc39b1b0614746bc439b8a9a36321c9c3931b0214746bb43938a9a362a1c7c38f0b9a346a1c7c5291a4d0e361c685cd1a310e362948d2486b70d6c2e68d1486b714a4690423f86b60e3411f8c4c871b173c62d435b98be31a21acc35906b608fc625435b8b9e31621accc5f18cd0cd619a8359047e31221acc5cf18ad0cd662f8c6485f70bec19a823f188d0cd62e78c5485f7317c63142bb85f60cd415d8c12866b174c610432b873a0cac15d8c108657174c60f432787360c9c15d8c0e864f) (q (ReplayFast.packedGroup 6 0xf7e45089f3112d009e01380590375080e10183ef07bd25de66d8d4f19de250c46b497596ae173c4a98b8717121ddc5b485c692e71c243324971815e1fa2397c1e10e5d25be147859d04fd25b616682d692cf02041114721882609a439087c092cb20343f4483b8142099a34fc69f178a2ee23e3c3ef0a3214123abc28f03da0a2235dc17f0f8d1ae62f385eb058d19f6095867c8b2b16544ae438f871e1aea19ac38f0d710c9e193833485fb0bf45c542cf859e2e3235dc83b0d750d6641d8d3e847f0d643ab823f18f9258e1ac8c78922f0d6463b438d99fe0e32264c4c912a9150e2a18956853b0a744a847a3802a1e8a485c161122d23ae0b0890a860b0c144ae46fb92b614b437d48af8e1a22ba42fc53d10bd206e4ab891b0ebe206a11ac0ab0469239e24a84a90956254c31c88988deb0c5437a45dd92ba14f42ee402f808e00ba1fcc3f911cd18163c585c30f1a1812229c46908a5203e4078954887f25740808127087d18ce33686110c661822190c2e70641196632c8b7e8b9f169c2e746e98dd2254207dc08901f50e861d0808f11d5258648d85ba929f12942508968929b23f42b343f787ea0fdc12d494b8ce2140a05bc0b70c8925264af855b066d251e24d865a928b23e44af494399fa0e3223dc95f108611ea4a0c3fd106a0cda49fc04b0c851e8e1fd87a28e071c0c12d493d905623e42dd46158c2a182249dc83512bd242e0ae8727122d18be485862e927310a42178135095618c249bc1ed126b0a3c11340d581aa264c06643ef87de0fc412d40af815e25422d6c5ad0d7124ce6358c72805f02ac0b4802e926316344ae491f923e17f44ad492f901a1fb2496c0fb130a03fa030c06100ce089a494c95100f60ca2493c823118a1c5241ecceb0a5320f467d85288e63008400c89570b220224398457b96fa15ec5bf41df96fa077c5bf4925809a148a490c73112ad02160398091044d01ae0358085044d18965be8b7f0ef21892323c021003e00642c88646923f338c1e08ce4923b20443f449178b72245638686648dbf32544e78c9686b71b7c1ad48078ef2201a487c58d1a9634d469c49098be617c42b949078c7a20e444b41a192a606844c0819e8217042c4a8490592ba11440a080de860b2314182481582de05cc12d4229902a2542089c7490226045c2d0406f844601bc114490397822f5a199c95115aa0cca3a8c5cd10761d42480c03511ff072c0d148f7858e1992323c3db0c8d1646127859091d72544056843691d310f4087844491cf0e24472c2d9061a1e8a46fc031067917de2f78894891b124c2464285818a031c2fb83da84fb0a144c9827c912b20343f4452583c21492362c91b0b6111961ec87e888bf355c6ac845f08c912fe5e686c5179d0bd617a84be90e310c4438448f892a123a442c0a90156096a229c45308ce25741338885112923661e4896891af20ec69e48d589760b5a469c9c3075523464ae84b50879233e4ae84b5088923362f985f104c510e60408083087103de07a899101ed232e04687b8918f20243dc48bf92b60ebc4c583a88a1b013428648bd879e1faa45cc0430a89020e0418950891f1c7c01b848e916b19c447e88ee90ef21dc4aa48af85ce03c2454c123049e0892452c0370fa122760958222912b000c134489385ca16ba448c7270cc9223e47d88ee8beb17d44318882911b20c438b424392ae091c4c68242837f25540df89830381222e14c8222911304ac213488392a200dc1e680d491030f3442c487f9166228a2d5c8090b5521f601b826690f70f3c3fc83a68aeb17d42ba48798bea218c06b4877808221d615a82d690e72094438c91b11dd218e082895080c703e403180f490c331fc4ac8c9f1942178463586cc8e6b17a439a485f92be1d7c2b3485d819e01ac068485985ca125419e40a184460284113485785be0d1242ac107021225a2423c13904cd1cae4a9861b115a18c21bdc49506f51ade4a98133006605cc0cc42f58e560bd44ac43338f520cca34cc51f074d1a4e40885ef0fd11a3e1e783d90fe1181613d8268873f0e7c34945ad8b5a1ada1adc68f0b5a0d6a1c9c39f072514a62d685288b4f181434c42fb8eae0bea19ac757066906e630281b90b4e2fb21acc75706b11a963ab86a485fb181417e42d38c0a0b4a135c1b90c0a09aa167c605059d0de630281b906f1157630281b90ab917260dc86050b9121160dc86050b4e2f9a1a8c60503720d4215ec60503720af2199c60503720cca162c60503720b1234ec00b0d391b0e1cf86c2873b0e7c1ce4697873e1a5a1cdc39f073517361cf85cc8d771a3c35d46b98d1e1ae21c6c5ad07190e3e2d68d03071d20f63478d2e90771a3c6984833855a116a23ac4750956226a410c5e90fd1207e0bc817d04b5207613385a105c210a240dc95d030f05241234185830a061c12d46c78ade2f6a362c6c70d8a09a240cc04904b5205606a897d01a5204e08d8266901f06ec4d681c28dff254c01d82990dfd201e64a8387192d200601880ce8fff00c438f47f786e600dc1a147ef92b6020429683a48fcf0a3c28547e582fe0aac1424283855a02b414147e1837218145b5835086e30dbc1b889688fbb20243f947d787460bbc1b4459b8102020c2cd47d58ff21faa3e8c95101a2262406a458f92a200ec1e6858e8f0f14b43c347c78556) (ReplayFast.packedGroup 6 0x294e4af88fd0cee140a528c07b07450df61be80e8949f171c2b84a4d83e207cc12d4833815a20ca185c36d0615292e4d98240946b28d46ac4a498ae22eb2523c5710ba929161c98a438c3213c236bc6cd0c0a1b5a520cc75191128fe64f8a1f19851f0e3e18a1e8343254c146816703411ade4a9828d0d6d1ec646b8d930f6128f666b883c8c8b2fac193407180e219123d8cd4f1abe17343d847af90461eba3bec77d143d28ee28d813309520fbc2134a3987fa208c51bc4a9141528d6233846904cd279641188c50f5d084e4668302841f083c10984269347011c05586f490ff20d431c887e8c1b183430f89a283fb07f44f24a3389a6167a015c031005528c640487f08c5302b414786289113146c44447f38ff21fca517c835123622d2516c6cd0dad1c263848890945706d42b94a2982e2104c2e585469297257c47e894a84b32f3412c8bce944f02241334a2583c2255a323c8170c8d1df6640895918d60dd43be46ef8e1a1bba1cdc39b0f611f0e640895918ea32243e14a238e1a1bc2510c75f0a7a16ea134c27504d127a63c5826888a725746a28d4b08a51a5634a84f093c7143c2898968936f14c447c84268fc3278c4db87e08daf32ac36b41b9936e278c0dc46ad99561ab2299ccab0a6509ae4db826a86f326dc4f183788abb26dc4f1855c8b9326dc2e44845936e278c4224351936e278c1a842c5936e0b122b8c9e30ae11a764f1869c8017278c0058ba11769133e4f484ce89e327a42784a1f995632ca50ec9e3173d286e4f18b9c943332ac65a4a178a62146c2814a15857e228a505c1330a36109a3d8c9e90d2e1ec2504c56f176d281e45686391131281647c808112b507de0fb84b5112d28064f189b70b9215c43a583508d931b24193412992a600ec09449fd809e0b5a4fdc9cb067504a64a98129033312a40cc49f982561dc24fac8ab105622624f9c13913e302fc13349ef89520cea4f6c1330ee127ae63f86df190127a64f4895d1b4a24ac6d349e99b4a150c6d345e3978e178a286c50d12b114be28c895f0a6214bc509856684b309644ab49e782da25524f2c1290e01278e5c981ef17291b1e4ab8bb9178a1b1a4d0c42f134210aa4f0c5910c0d277e02c82669303356c66b8d4b19d626024e9ccef0ea1274646b8d4e91bf0f3446f49cf879a271a078c2e501e1273636582fa93930b9428c842e938f00dc1a34257979a095c5e749c3974615bc5d589029383254403e83cd045105d61568175052202b42ad8288857b26dc57287a9057926fe3328262937b04ac08f49b98b220922199c333136f2afc0578ac08dc32eb45e086e0936b245c646475192861d424d6c66d0cde098a12fc3a304be0dc24d2c17f0e5d268e31e8608933f0b8419789a1085d266e13382e30909170e64a85c3192d264e1938bd717d5181664a8605192d26260528266930314a469c48e38f4e2472468c8d10c55035e4a887d101ae0f3c2cd48e18252109a039c3a700e60eba193c981064d0bee4c082fa8657260419546a393021a8a15dc981057523464fb85ba8a2b0f3c33345118a2214540e647e58ab608da23cc47912bd1d6e026875a8f2704c4228842c8f1b20bc22047718a5a088a39ec3cf0fd508de3f28993046d19765be865d16fd1cd664a878d192d1b862b78bd68b1b1fe43f844539ab635742c68d350dc10dde6ab8d59110e114a05ccc95192e02e41bb473191f221ca326c64d13ce18d2323c7710e7916be2f98302800b0014134406b80d624a204dc957055a091404d81bc8b1303c424a84e1814610ba260c8cd0fd10d0e03d8646807f00fc4ae41b792b20e8c27040ef92ba052446840e984a609344b440c589ce13fc27b838912b603a407580ed01de00044ab8343060612b405783cf0ff225442c4873112aa16a411b850b0982226c44b84ab106a20ac39a833d0b5e11fc0628089036e1522398c4f712ae0c0c4a88589095a1fe41e788cd12aa210c4ab84ef09ce13fc2d488a309560cf401d89530e2a1cc42d745a98992231423f4589815e25544c884e5830213021a1c95111c21e4c41a84ef09fe13dc07480eb01da00041a1895512ae0ad44ac88e313121cc42c982bf07460da42ed84ab08d50ede044892c868725444708793106a13bc27f84f701d203ac076895512b2255c15a804d11c61cc42c9858907460edc1b485db09c20f3c26484ab068613942d448e3815a266a2c4c957056a256402687310b261622470c9510712256c3fc87f107b21f543c9883512b203ac076800112aa01341af84c909760f7c4a98747120e23323c9c0eb01de255c4ac898d12a91cd64c7880d1086238447182c70f4e174439a87ed0f261ef24c2c7f90ccd05064ab824f0282090a1b4c95906d22614160499b855a11b233ac6750cee098a4ccc959098601341af499792a20a3c4cac951020624a246cc3d311b126462f882be931b26344ae498f8bda2592235c4c908d6227a4c6c4c308fd26260af80af119a0ab4236498392aa0aac0bf848093032fe414e8bf6859f0b3c5b58b7288a7355c2298d58899313240fb8959118a25724bdc9b3044125e64a986db0e551ce617a82f10cc111fe4ae853d08fd08d64af83bf0e7105de0bb82348bd725441e6803b0bbd12de25b895e8bcf179c2f58262839b07340e48968814f099c2c8807f00c301ac0428061014d)))) (q (q (ReplayFast.packedGroup 6 0x16844d04acd8bde20343f4405b80b606ea565c29500c104de4ae82510b2216841778136911704cc44549c788a20e8c4e385a095931bcc281456992be10c42b4450d81f214341ed4a518256096a270c75712a11236270842688c704c4213842908c61232038c07104b51436528850c82a710440a9822480e329344428070958f0d8c528c10106bd112617784488ee70bd43b9835e8c8704c452840ab8156190a557c13d155d2b164af85030b7607bc40d43c5878a06f2561c2f10cf52b0629986ae84a7255c0f3853504a52afe1ec87e884a7094c122425d86da0dcc12e4abd92ae25744af80ef0cf628842b386850de52aee0b586fd03892ab60bb825a94271b6c30d863484c314c4112425d84c20972311c2b50c450e464138390937b0bbc1334249861e0922497c95f0ce211e2467c95f0ce223f450940618b2201841334569923616fa204c1e31379045e3a4844281d3164408b80e8880b25740a488ce849309244a841d582f6096c0258480823b075413340f3823a03ca1eec2b507b909264ab8aad12be092448d894d05c20b6c55d83fd07da101420485bb0b7e07bc14a82250b2201142b489a3110a0f6c497825a95772ab4124895705b60b8455d89bd157a17bc40687e8957b013415a89a3110a096c0458549020a0f6c2c88476925f022c2a44569897607bc1128591008a0a5412883a31556246c2b487910bde24ba55dc1ef0b791c863bc865d0e412ae60228362849325741f084bb12ae2ae455d89a3056a01344ae814905b616cc4de888504b6022c2a483db049e092255dc5ef101a1fa2079c0f309b125364af867112991b16362895e957304740798136927b24f44af413792ba052422140c7818e0282092c125026e080a55bc4d51ab50dae13383a3008a0daa55ac2b509011e1640685ef0fd109964ae8d4709aa1e120bdc18302f5027604e80bd037d0986132826104cd0aa642a8969055224b2559c957056a2aa2558c78107071d2c52b434986920e0c1d14aaf83aa203a0f9c1f30d112ab63ab895080c301ec0304aab85ea1ca41604aa992ae14f40a481bc830f255c29e818692072eac4818644893b127417447818b9e1e0449c4aa7886222423abc55b015a1d5a552c2f50f710ede08183b695472a8c4ae411981e604641b04aa3827e114406f4295849e0a52305c61f0c152a86079811906d105ee0bd825a852b04c4112422b852a08aa3abc17f05621d5a50ac8ab10462852509c5671426140a07dc10301f52a7e5eb832a94d70afc5354a9d87fa225a547c917151d28ce51983169537254456a82bc9533328c3564a658bc231aa2c5c1710b1500ce188803292df2564640837514c90d760f5896e86630d7419849ff8f7a27fc3dd4a97811a03da54acbb903712a4e195823e871b33ac1c64a6d815a29b238cc963191907fe0ff868086470c8c18e85de8e1b17cc2f888cd0e320e46386889086730ce41c846ef905a1bba536c29102ce29b2548c2c50b8d2a3e6468a8d9946286a545cccf0db129be5378cc2939b147c04082268e6b295450f87350d9a12fc4e6458d90121632530c59b04452866021806491ef2e8c5d585d314c1211613988cc8d4b2e8c2ae89cd14122112207c1ff081d0e0e04480f686fb1f2c3df425f81d20e0c1be425d84be09741b8440f92ae0ad42074203802e004c10146a382ba058447b460d907219b4306467d87ce07a433e423f8d4608fa15dc2bb047d133e35186a486bb133c1ae4339899e0ce2356ca190d59287650c8cc89437286466342fd85fa2872167c2cf14390cae5f8832a92732e2450d4805900a24e2282c50512bd1f1e3e3895e90ff231443f417583f205d2544c80912b20f6402683629217057448547a380221e8a0fec3f103f900ae055802a88d712ac2354309809e0c2253cca7912ad27ce04889f28dc31b844ab45058a3e0efc2824035806a1b2e08281cb0082019217dc6cb05f5274e66d89d288c3118423183da950f043c1ed47dd8ff21f7245cc10511712a16045825a950707cc540c075044529fe03a86808cb733bc6678cda810f0bac32d4071810e01c20b2c16902ca096a422c84505f523ae47582be946b28d46ab421592ae079c10a824694fb06f4033824694f72f5c3644a7997721b821bec37d0b211cc66678cd6864f133439841b983720c9a53bc8090e9d0d9e4ac83a304ce0bac1b347f3901a1fca4a0c519077e25023b6c51b0ed9282e1f78a0a94eb15c42e94a29833628a2365c3790ade1b2a539c7f90fe1297e40687a70fd913c62e684f092fb01d41f7419f94be28320cec19f12fa06724bac9751435287e6508a1e94bf22ac31f8a5e94e3257c163894a82df0ff41f1894a8253254c148816f025129be6398a648c330f3465c44f1873a0e4c267861906ba13c4198499d8746176a402c42f133a10a23fac7f5100a1fc2536c2b1051129ae2b9889693b3276417d41fd82ca07f2534c2b501e900ce019834094cf0d646a74317809e0c5a4ecca470d9510ae21589d90849293e635895919020dd451649e9992a325c39a89e890c32d5c4a9895516d61ddc52746df943e1b7c4304a6599122952531c8cd0fa929864ab856f17ad297e2dc88a094bb1fe43f5419992a600ec0cc4115822a044a52dc4ab134129665f7832a94af2e1c50d4a0d9136283444b485786da215a52acc9f143d) (ReplayFast.packedGroup 6 0x1de4134811c9043226441082c6850f06cc31c895505560a1a230c46110a9157e149855e8e2b16e438a48fb905623ea4e0c95102062702001c57900061d324c4c989027e099a58ac80914e52c4e21885ea93cf02043e948fb91f6140a174c62705d104be0e3812f034516ee4f384c90b752c4617182c385860e92587c95d0a7a0f8c48247d78fae099a574c4ab092a28420fdc1fb06052b3e41a8ab5918a225a557c6211125292e52581bc83f717cc0fd8aae93ef246c4b089f70c551cd652a87350f163252557c951106a231444b848112ad2a2e2948a8b19d926be05786d1050d120624089af10652a9e3f487f1015e0f3c114463792a618dc3184a7f858e1d9a534c2b5009a07123afc53d0ebd08a64a883db0452099a382c3150e091e1e14c8786833b254c09781c70339271e0b587a492571e4c4e289c68a87150c495895c936315bc4ab468d8a3607b434644d1811a134217ec2fd16fa0b3c1698b5716aa26c45bf48bb895622ea183c951007a0c1a021c04312b11d7e3af895e83ab07544aa434986960d221a8c35114d1234e00888d291db05845534827956a25522ddc5bb12a919fe4138ae88c4723145674153881a054a28bc62312a904965578954801f003c092449d861e1272101c00f040514064af85170a01129e476895e83ff0e2c0ff4409861a19fa14fc29f094d0fb61f684088ee70f643b9431b83ca29fa0bbc31b02ed1d363a68ce292c325844af4b0d803a006408e49158046007c08e4641922a0afa272c64109c928564628a14832f065c4a94057892a015a089c11312b52c2e173859a84f709ec2bc49a78992227a3afc75f10be283c3154989838200a44c4473792361f021cdcd5b1b220e6a223c95d088e269c221472d8ab60fa439b45e7857e098c2f3872c8483024403482408e9b339448f874c9613256c17286fa960f02142d1411580fa16844d0411385b20e9a088c113022a04442d046e982061ba2576caed12b9092e048806904952c16462882307bd2c0e41a8aea8053070401482d6960317bc40887e895ff231448488969423284444d4afd935206ea57bc14b05ad2bd6456803b12a52b364ac84c3009a2b344cc4af39056281a165c303059526e64dc895695e323e42814947928e096a0ffc07703fd2bbe404891b0e521d7233fc2f10cfd2bb6177898c8ecf18e43b34aeb918a0f7a316c5310a3e18b2380c1e102f204ac380413792ba130c392813692cf0a3c28f81ed12cd25ae6728ce30dca1b9c3e747d383da147c05047cf8f9e1f4c4b54ae98e162242550c95915420db42ed4ab792b212cc178835e924317f465d426192ba0984133409792ae16441338225012e090a371c26705c21212068c951006e041406844539486114c3718ab707250f2e04683cb1241134640484d09197232c07f4ae799da14a2447c957056a206a175c95105b20b7c442826707b6220a024c671111d010e1b483630086012413382eb04b52b8e15a83b695c30b942c44adf92a20f3401885de86ff0b74213425f849e094412f837f070a099a56ec26707460bbc1b44adb954222fc090810d06d106fe4aa86fd04ce04fc0df4ad982920ad41254ad7809e1982345c5f30be210c43458262845301f41144aad8c4e2ab2470c49711c12b4e47d887289e325540b584bb0b75114e6a28d3b1a96114c6b084f081df03bc4af4ad192aa12ec0268622959f256426482cd06be2b364e58360894f0f442534abd913628465088898876301fc04283b08b070a442c148d3903e24fa1d4c95b11a60ea2558c5a712aa2dac5b98ab0952f256440487290cc12a1617283b094d30ccc2d38b7314ae29e2504c955038223a437e49d7915a226219bc95f0a360f8c19b49b7811a1ef247bc08b14d106760ce895291b701d4445478395ca1ea42e4411d96fa2dfc4aa878302391dfe02682b108ca03e22f5c95f123618aa2ddc1cb008a10ea2b1c9590e52205c33044a7894e1dfa2aec8db11ba158a270c95f0ab61cea240c28f03c20a0a22ac95101020a642f543eb95aa254457287a90d4906e619985a716e6295c2e3857111ee2e8c2ae81b914121b22025c30f00950926093810f06c103be29e849880971384124804b07fa252a025c4e10492233c4ae84e1049225342a1817f0976255c155814901de12041788045009607d42ca42618b420bbc223424989c2092456689b7056211541fe83eb07c20fb44eb895d12a2255c4af88850faa0edc48d85db074616fc2dd8131049e07bc130445592a22a14270895f159a26dc158804d04921f5424a85db157a20241a78a9708a92af625d84e1159a01344db82b1150a255c3ea8249092a176c36289a1157a26dc1ec87e8957b0d7c1a4813d017a06ea542c9b7060625444ae895708122b34158804d0976268c54289b7157d2a161af80f705e22a124e3c13108a210a24dbcacd09c2257c12480af0be217cc4a889b707fa0f844eb895d12ae0ad41db8569123607bc26685bb0e4e14c44b98295133926de4a885f30be202bc56684e112be092424a8957056a0edc4db85f30be2257c2c68ad112a202bc15a83b7009a125425d895d157a268422889c70a1a1a3a4dbc5db06e60db41d18591026226dc56284310de62b3c4ae4ad1886215a4266872712e52af62f985f112be23e43798ac9157a133417a89729593257c47c8ac8959f)) (q (ReplayFast.packedGroup 6 0x233439386a305ce2d142ed437f906a18e444b8327118a132401789550bde08dc057837f09fa0fc41f78489119a2cb439386a315420e44173803112b60cf4517868f018e24921bfc02f046e0dfc24488cd0e4e1a8c173888886ff00bc2f78955015e17cc4668b2d11da0b9c2ed848d07462b8c4ab436387e22222193c53111dd00be4aa804d106a08dc057815b02be09cc341863d082a132444c84ab005e07b41398237091202bc11b85ef12aa09cc41a8a2f0d0623bc2988415118a132448d832707b229cc2734327809a0d7c1b18101124a0f6c14a8956805f256c28c832715a600bc1398488805f13e4139802f06fd13e64a98a7f0bb20e444c5807d07de224a193c95b04e6146424488350c7a2264255827302be056c193895b010217644a98787005e13e427e84ff0e050dfe12d83ef06fe062609a860912ae052c15a81888bb3256c53f85d907220efa27cc02f04b6039c50540c787b6030c06344e7809a255c57182b5052a0e8c555804311960f5c1ea80e5020e0f6c129894f1541105631e8835112d0e4617288de864f058c0ad8327115a256c2c78952846f2d1c4ad85f3072217bc4ab80af046e0f6440489590672255211bc015001a2d1c4ad891b04e217cc21888b5149a01d44ab868109ce236c5aa8953052a0ccc5588bb9138613ec0458ba3197213e43f887fb046e2d1c4ad891b04e217cc3f885ab16961e3c43886830d1508de20a89590be610c4341887111e208dc4aa4415919a1c9c476878f0e6d0e461c883268673013447b42378666169c16785ef0f522b9456a8ab117621b1c005869f065608fc69a8cf70bfa333c05782b515c608dc4968d670ece2c6420a886316d631ac25586590dc628d454a8338969716ac3c887f096930f3c3f84b4783fe255a46dc015001a293446d467992b60f3417283a68bb3256c1e685d88c1f229c30744f989ee01d427c868112ad105631c8679112e230c20a84170fe12d16188848907de22225a1c0bf0449114e69a8d390f1217341ce845306612d06025895a967f0f041d24b3d80420064147859100f607843034b3b815a0ab41db473b92be0efc39d4763815a22e22d4c5a912a907764aa81dd0ec52be64aa82ab03f205fc57c4afd92aa130c0a48b37056a013457e476392aa0ad43b14b39807a00ec31842d585aa257a2ccc5990b6d25be3778212841b083433046df92de1b7c52a4a1f81021dc22a5c0ad07b6152a366ca55143e27ac36649dd93ba256a584c95b079a2c2259bc955009a130c43a4b3592ba0bc44c643399a8a0ce257dc01505b628ea2e2c8230b8920061dc83b3039918de4a88081079a0a3c4004597861e05fc59444d7809a135a0dfc16b0046007c00d84b5037d05664a9815d02b222dc2cb863695f325544ab895d096a00a2085cafb02162be230ec2e5092a0f8424684850746273a12ac25512ad12ce15684b307ae150430e4b33899212d45064b3195fa0b5a21ac43503790b561f982d4964f32044ac83750d552ae617082669487132446282cd08760d7c4aa836302021bf24eec3cd15ed1a260f58688878b150c1e248d58d8e2962283c54309d618aa24cc50713ba1262463c16b11a907060e0895489db0ff42a184ed094d09ee39389be821f09ec3a6402992aa25742ee847f021e00a2205c40b19c5209639488c68d532094024444f92ba0bbc227844680f3256c1c580788d4f1a9c35489eb191927ee02684bb06bd18b619985c6878f052431643b592b601f41da83c7075921d64aa814910e927de5b98a56931320942f5434f8a5a0a5219fc34f067d23be48d88ee9147233418147c5978a2f6a384c5b913ad1b3e261870880cf22ac03342698cba09a235ac6cf159d14a616c873289a722ac45141c1827a071c0e04477815a2542033caf50956134a014c957029200a40c38aa900ce26221c9c9f712bd0ce66408963191a1a9c3e285331436336c35a85ad0d7a33bc4a188d71a9e357c2e6839d0672290c1c98d5b1a9634e42948ceb08ee335a4ccc95905e22662316c62d12a90836106864a8cab25540268955028a18b626182d689a727ec59842d592be14f428040a78002246c2668327164e256c31680a7010f0b5404341cf839e19544a941a192b20e8c2618ab90fad04b6011801f12a604b437e81a0898f132401440098a76131c004430989a60c22598c4ab15ea0cf257bc95b0102147c08940b992b2320405c86aa92db225c26482d688ef31cc23b464f8c36193a47dc8ab14211b261bc856f0d911f3e57b86148bcb23ec4af44bf899225b223bc96f1985093e127847688171f3c6724407880e102c111419992a604cc0cc425784ae179425f4b2f815a2542596c8b316312cae29885190a051be61e6803b0df12ca624a84bb091514864ad8521077a0e92593c0c50c5523fe21889f6807300e447f4b2592be20d44b04b238a362272590c9570292165258fc7fd067912764aa849d0c72254a0c4c1bb03120b5a58ec2b102fe02b41498288955f17ac4ae485990b21254018807d155d1cd652a8735192d209e4aa8183008e209a4efc4450a8618aa4c3c0af0fd1234e010802312b20c3c1d182ef09660da2384c14909b108de0258236838720dc38440bd817a277a059c0b30062234a0e0c9550382261c0e14b1b83ce089258cc6391421228641b88a0962f0b242b9889e84d3) (q (ReplayFast.packedGroup 6 0xb76578895e849f093c4ab42bb8dd2254215cc1ef135d02ce18880b281ab03544a842a991a2257a0dfc1bf12a90a4624c895e845f004457d400f82f2003a112c08d1049051e19985a7059e2554117877705222d5c4ba81470f0a2a6c2b88225152629e2148c0f112be255411782b1015a059c148813518d607b4144855b165a22cc31c895d0ece13141fe895d0562059c4ab89970a7a0524504422f95aa0ccc2d382cf16aa1e045d8814712a62554078895f026a31ac5b585c712ae2ee43638a930dc215c43d480ad16fa1f843ab8997023a0ae413c822f165a0aa44ac42b98eae18e44598629034a06a4596889912ba0ff429e88e885532cdc4ae40f185720aa44aa817f01e10ae64aa833315620ae45b585f715ca1ea456a8a0085732dac17e8147044a2a4c3708bb88553255437f8b6b05fa0ccc558814705720aa409a8c6b116618e42bb86db0ce22dac56a89550f52280457282bb0d72210c36a86010c0615fc2f342bb8c7208da15cc225047e0cac3708bb885532b541998ab116d60bf45f1814705762964147895703c208944308955026a31ac3d480ad14020a1c5728237108622cc2bb87a712c9056e5b9815b14ad0a7619786fc84771a7c11d4259813e0a9212bca59057508ee46a82ba846f22cc44c4231858a169a117cae50bde20443f4422597622eb42f1415f92ae2ee42b787c482b70964586865d04ad054e17882c082a30b842ed414780162ec434f41358666169c167800b15622ec434f84cf0d8d03f61ed80d881e302b44ab82ad08b5032e3948736814f10fc079833a812f0bec52740498c9a254a016c02d12a100be16684c912aa06ec4d484be805b17bc01783e9012e256411b891b015e00b40658955009a12ec396804b12a6256c31c85190be217cc21880fd0d0603c4024854d0c260e44040895702960e5c31a863b03ce0ad414e803d052a0b5c43c80a702f503c611b802f012e25641f4802d015e032c4aa804b12b617c42f9843101fa1a0c28c84bb0e5a254c31c804d1236051c017809712b22554025895b0a3204d407841478c12255c0a582b515c606ec16b814702f603141798adb06fe0f6c05e809f085105364668890828f012c0bd82dd12b503f62f988cd04f5032e2f9862711da2112016c2e7005e0fa404b8959046e246c05785f10be610c40ad815f005a00043938459111a25cc39b808d12b6146411d80cb12aa25641f4817b05ce256c28c84bb026a10a4213809d092605344aa8959097602bc2398959009a08c41eb84610ac1032e4ad851912b2255402682e707d20204065895305ce1a3c1af87f1045e1da431c8630819703f407b8109020e041408182b908c6099c5a48b10805b025c4ac802f12aa057c0ad85f10be610c417383e9046e02bc46684cd04e621c4193862710a21cb4025895312b618e40658397026a18442148081005a21ec3f840cb92b209cc1af86270e5a254c31c88b30c762564139862709760fa439689530c7222cc025895b009a0b9c09a86110852109c19e814d09261cdc22b82f515560234142814707ae0aa40a9815109fe22fa016c95b0102189c06284ff077e05ec1128771005a24fc4f980cb0fdd0e5e4ac82730c4e255425d804d0c12255c0a582b515c6077416b812504ce05ec0628ada86bf1dac3f8433d8f321fc44a982e7079e1dac11785b68643079c14a428593f6256211dc8e1155908c607e8a8706bd057e1ec802f07d2025c4ac855b046e08c4000815f12a908c601783e9012e256418785f10be610c417380af099a21c419388510b1225544ab804d09760ad4286415f861e05ec594415b8be217cc21882e7005e0fa404b8959046e02bc24a830f0bb60dcc1b6815b07b208ec438832710a21624133828482b71fc404b895905ce00bc18784950bb60dcc1f4855b093a08dc05783cf0fc60cf4018823105ce1ccc4a98495067a0fa43c7895b045e14640ad885302bd08c639b82f50e4e23341398230850b25545718956847707bc33884cd12ae000428d859115960a5458d8285025620642a2423184b603144a3415f909e2ce20adc95b0b12272442c879f0749025e48d815b101216ac34587f1079e139c057815f123616ac0ad868b10121fc41e7878f12b608ec1188aef0be216bc01780970ce21aa443888f3082a0e5c3ed87df0a3a21fc19044e78f1e0b9c37d44158f1e256c28c82e707d22c441d283c115c2099c1ed8882812f13fc277891b0b56056c34588090fe21e3c4ad8519079e0b9c05780810fde2c441e084150036025a20ac26707b6220a117c95b0a320a7436d869b0dd22c441d3805309fe20ea0afc953005e056c1f48729046e246c2f885f3101216ac466868b0862000417388c502be07bc33887870a3604cc457895a82bf0c9c43888510f2e23844ad825b155a0f34382864b0ec212b20adc02f046e246c05789550d06056c0af88710b56202413984ad079e1e44189868302b6057c438883f064e09cc394822f118a0874026841512b6031416e869b074d105637a825a843b083410e422f8d0618f430f883f07d2156c305860912a608bc24b89c70ab900be4aa802f12b22c0c37f4391909a21ca1bfc0f907b2232a017c02f0dfe2552017c02f0c7220d44eb402f8c7220d401784ab113100be4aa85ef106a02bc1bf81ef0ce2255c28d8ae3052a1d9c01782370746) (ReplayFast.packedGroup 6 0x50c0418957056a254c0b5895908fa27f4364408392b21ca44048083118a19820cec9590e22084c183895912a605ac4048309033a121c3a78a310c1a0e1c376430992b2020c3644307924e2562174c171021d042e63f8c8915aa256422a810a85af0f9439281f507890b564ac83c30c920bd42d4429f8926149c1e8855e84ab1ea457287830bb108e60ff83cd062614a412d4169887e2dcc0b485c90fae1e62002c7790cba001202ac4ef00aa13f201ac3730069074628d81d10dc508d663f89590e32071a0e5c3a30396099a103cc7519121b7a102c51b1255074628d8792835f2f3c12a8bcc831f008c01085c282e305c40c78644835706ac0d78644839b006400d85c281d703ac33d41c7951a29943994083810606c64af86710bc905a61c18332800b001408e40ab92b6073428886fd00fa0ef41d5408383da020a015c1690055020e0418207040a02ac0e88952815729b44a8408381562434041804f036229b44a841b192a6071c36d861b0c72249c395895d0362255c29e82350b72260c22042358db619bc2e0866b0795071e4a98639038e25e20e8c8ad0c9d072653b8958838f06c41848306830712a419f40bf80760f3417286f9139627ba055c0bf040a02ac22a895a817f020c30f80bf08aa256a05fc9530db618e439581b114660c1a055c60112a5020e04180bf015622ac4ae88230d721c3452e4083817e25740558083165a254a041c0ab017e257447d816d0f5e208c45586b913ca25643d9895b12a2013c0e8866f0be222f43c287e907b20a7c28c89570b7610ec15a81c7001203dc0468089065a099c041811910020e92055c1830b1a02aa0c1c959009602ae0e48953017e257449389590392255c4ad80bf12ba254402783e915a21e940558183046902ae4a9861b116e1b6c56881ff0c4e18e4318803d0f4a02ac11a41c9817e257416a895112ae25644ad81c907fe100433141c992b202fc4ae87a512ae256c4a8804f0a0214d429d878503fe0ad425d816b0876145c19581c905d208e424883d501ed0b5641188c50982134a0dac85506fd02fe4ab80bf05aa06d42c68149009e256426187f90fd602bc2f882b50f02139416b42d5817e22ac4ab853d009e256c3ef8a0711321eac4a9816d10e902fe4a887e312ae0b5405f895705aa19c41f98957029214f40278ad3166a0f7415a817b078d02fe4ac867107e612d44ab81490a7a013c256830315a6193445183cf080a23a45598243056a022405f8267085a254c040854d0aea1a8a3f1c7e312b506d60da87d48fc7163402589588fc317c42e7464f8db618e432744c1901218f43a284c08fbf0ff441585008fbb23343ee47db809e132430546e98d9a330a2fbcb730bed1a8e027814b101d074641188fb03a21a8a331c1ff15590c165dc86e912ad087e4ae8729118a198c10f83048faf11643a58a488f9f08c42e987a10eee2d5422c85a683fb07f447b825a85130aac23b82888f4b19c456947a19492169a3cccbc10dc11e4665d8a8c8f17295427e4781915616e444c4191954609820c5c191031615923b8c6e108b22f0230bc6170af101ce172851900e51dae30e876992b60f3403b87168ec31c6437a47358912050c4b6473398e613fa374ca490dd1194e5248a748c2f194c20545899756162227fc4d709fd117630b804886f311744b4410b98d62b945aa895314aa1cd464a8c9702160de41c0878b04d11cb61ba8a8e8b3f231448343098612167a1d7c95b05ca14641d746159052185238bc95b05ca14641d3409b83f2026a387c089020603fa385c3ef085d1c161e787f08c271684309470392ae2ee42b789d88df711744d046f586ea2a32378c56f12051ba65e086e18ade264a36ac3fd07c22aba34cc7931335125e040869887bb0f744ab419d92a6125c0ce46c9918a2a5a35cc63d11311ab61ec87e88d530f3c3f541cb8396011403246a788ee249225fcc73097d1a8e13187270e2d1a6e0bf87a4864b31d4192468b808e1c3a340c95d09b2276c221464d8e161bc2325c957144e26e2322c9e906ea256231dca9900aa13e227fca8d09fe01564f58c88804b015401281ba8c5332e43d08cba8153022c02683db0152152230fc5ef12c91876059825a82a30db40a8448f8ffa199a12fc25f091d184e1f089a086670ccc49c8b6b0c59161e2c386e28c172cc44aa46098c72180e37f89548c0318e44bc409992aa013415880988bef295c3a582c48bcf07d414345d9948e1d2c230403f87ea0bc401f437d8b960df22eaca1312a5174e24c86c68b6b256431385b504b5173e40487e88b8f2edc523442d896a2aea214c42d138a10a22dbc9c9091a211a2d3c957177215bc2c4cbc1153d15c64ae81490bba277a162c2c512722dac548423b8d3a08ea12bc47309321a7c3638256831306244aa455d90521f3a28ecb2112b909ae118826a89ff329450d44fd994a287227ccca50d5913be6518a1c89cf258c35344d792c6323a267c9170d4d12fe48b8c8e893b2f6432242fd85fa2eba005c2fd00150b3e1678bae89330b3c5d84473859e002a231c7e10ba511863f085d488b31f845d643338666173a21fc3330b4d0b1616285ce882b0c3c30e40298052255a1a8c3510d910e5e3eb8958872323fc4af435f9626257a19ecb1112b50cbe57c89568657231c4aa432789ae2552179c98912bd))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc3698631045a184420d88a30e4619221b7c0ff12b202f4404898712ae0ad44ad87e10b5e257425a814902ee257425a8671047216841638570837700b41c840bd81fe2cb431c88b3165e257411b84c50aee0ff442188cd0562255c0a4836f009a0edc3bf8465166e113c0dd833901790dbe31c88b301fe08dc4218577119a0c0c4ac40bd903e02f4178844685ff0bfc3c485cd04860dbc19844018e9627da125c95b00fa092c1d243ff84860cc207fc95f0eae03fa1dac2d519ae16b417583b487e3256c1e6871681ff03fc2f7880d0fd103fe31c895b12be146407f83cd05ca0ffc03e8103074a0fc40348959009a2cbc2b043dd801e187207cc04d056a256c0ff8b2d05ca0f3431c8519142212ac1e583dd11260bdc1d289cb09120cec0a18095017603044b680f912121ab21eec2e5079a14641ee43ff92b603fc596863912be2c241c583f112b20ffc2558a1087ff256c02483cd0a320f2c44982f7025612221f8c80915fe1fa21eec3cb0b6e0f4601b837306750f2e17283f107de122446f40ff8c72256c4af851912ba2c241c48957029214f415a83cd05ca0f2c03e810301120e9459780ff0d16092a1e5c04908ee256c17283cd12be14641de8105006e1f421dec95d07c6168424285dd095613120a2c3bd0749045e026895d09860dcc01b87f7020a019419d8489124a075c252814507ae0f541a98116878f12243fb43c3858a1d2c06643bd80d215821c1c6bd151a0e0a1dac6bd12861ec21d6c9431a8a0e1e18387b0870709bc3ac838306610cae3ac832a87071d44121437f93a609e21b7c39d06b31b0418384d51a890cfe41e85cd1a721e2219bcd3905fd0cbe63f89590d562994267432d85aa335c2d682cd06571af44a1827b13a20cc46af85cd04f102ae4a9857901561172193cb7312710c261ac8d50860f235c35f42ff91ae3542175ccdd19e10b5666d86b2859b336c67842b78d3a1a82153c4730d3d002e005869e853f1a7434f427b9b221b0a13ccd910d2909be6c986c284d7364c34b42439b261a5207dc3b701f5090613d826280e701cc4ad4009856e002204dc09b12ad08e61f486d483bb125c4ad41c18aa62c720dfc553053d06c65258956807f00fc4ae419f832a118a059c00d016506763b08234832b0ccc22c411592b60b944af8671165618ac0ca88e70a86168408a82410749020e0418444832b257c338850311ce175a07dc0fb0e1e0f6456b419392ba25340b7854301b506465728b55058a2b543b84177804a041443b826f0dd505d64ae814901be1134261873f06de0dcc153851c82db25740f6833682d70414020837e824b256446283df14561982073c0750b45036e4ae84c3032103361358a56815715e43288616810f1b244ac40838a862a94223404992ae012404182b501b6255c15a8049010605ac0b6804902d6255c15a8083024a1e944af81ff02ea13c40e0817715a20c9c3138aad09360efc043826707b601f4055867f0fc22852055c1590fd612ec0b587f9079e033424585550a9e039c0554175824a020c33f89590fc228520b6c95b0ff216343c28959009a0704568817481b706c406d8afd009a25743d788fb0cfe00bc0b682bf1322050c3c287e904e20f6407b80890912290a06dc2b512b220242c687e113ca256c0cf895d03fe13240a4860b0fb6011c1fd82d501b618f431f819c81b71e042f980db0eca1fb20bac4bb0fd61fc405783d90672189c0e541598bde02bc1db40e787aa0ed40738284819b06540c980cc824b01240b5895712ba052457e84b5037e21dc4ac8809036214f41f988e9154d04861d1837100fa1482024c9530db6186c04186390362056445b89570472254c36d89570106186c0ac81210cfe26b415a863908ee01240ee804b12b612ec0d881ff009a2b44313812502ea1e1446681cb0fd108e6596889b0f022bcc503895d09921c6c1fe853d03f208e4280412192a6255c0ee804b12b604840d841dd83622564493895d07e60cba0e5c3d9101214320cec74504c505d602684bb02fe15720a5cae304cd04864ae882715a207fc04e40a792ae0524207408392ae020c31c863d12a6029c090814b101a17bc3f4414b856a013457e895d11d61c3433782ff011a03dc3564121810618e40ce8952814f020c31c89530c7a25644b7845512b502764ae83fb166a096a041c09d12ae020c0d8853d0292283426482b5039600ec3058afd005e01044ac87e1029617cc2dc8899095628c41e780a712ae0ad40d8853d029204840ee826682970c0c4ac409d92ba020c41189d712a62834462895914222bd425584c912ae06c415a82cd005600bc0a58143027a05d42f780af076e0e8c36582671542122404e870d0cda18520bac959056a2bd43f583cf00ce1fa455f880d01ee046404481748473255c1558279005107760f381408397255c15a81b10a7a052450684c912a622b450385d514220ff40ee85dd11d207e41218a7d13e1067622a895a82eb0f6c0e54083810606c2090c95704820d0a04ec03b12b60f344e083bf00ee08a4175833b02420eb2041c9570106257425a83f30a7a052447485dd02fe02740f382b512ba14f40a4824b0685027643b809d04cd020e4ab80830f4a05d44af40838106254c025895b0c361b6c18788ad0c722ce44404083833a256c18389530f4a257c4ab89a30472) (ReplayFast.packedGroup 6 0x532020c95702fa06042ad8d6713760ac44ae80a71566061c40f83fb0112051c2628b33095601042d082db09c61c2a0b6c28f0501053610d80cb08ae35143e5857d00ad051e4ae81490a7a177447489f0828b00ac05682b108d90486277812100a904fe54c863b024317844994119815a0f540848924822b0ecc1dc896882171f043dd83d9037d03fe4ad82e5079a0482066c95b00560ac40568b0907120e2c40f828f050102fe0a488e9023902764ad82bb12ba0f8c1d780d10b4216040868267027e11142648b3308ea2722001c3b50006355a02bc60506ee0e0a024cd3505fd011e2d6832a806b31ac6398c7f136a08d402a810b197100b6054809c805700ac016804b12b21f8418185f30eae29c2015c02b101a17bc3f4402b805600d459d8956808334d44ae8d4709aa0e1a01ac959005620244c38996805f1464542402b805a00ac4af892f129a233c4ab83fd0a8625740a4873f005e064c55184c301be041433d844d00ae0f643b1402f805a00ac497895f108211ec466830312b100ae0248047005a01044ab80ff005e00d451a80bf19720dd40a38c6b19ee333c2fe8d35019a00ac01d804d1012167c518898704261ff400081fd06aa060a066cc810d5614cc35785ad15ca08c43bb87a9005a2b54066849919ee333c5178d670bfa012469a8b6b15fa1e0c6a28a490d7a178c1378331048617346af89d112861d6454689b50b4d00be024802d008e01044ab80ff009a0ad40e1858d14e629741ec85f30be202bc4848991119a22e44d68a6b095213240178189027a099c08c8249085503fe4ac808710121ca4462859f0392083407f830314621f8410985f3024a1fec4508317047a169417c88ba81ff070c3ee40418dfe01240208047005a25740b7803501b6025426f84db09ba05b204ac4a90b0d020e2c084c90e7101064ac8809005a261c024895d02de011c15884a914621ff402080490952063406881d08083020c02081d0810712a40c5829d0ac9011e023895301062cb41ba8147012a202464086ab12ae0ad402683d901ee022c67b8ccf18d600b45178ae516aa0b143d48d670bfa012469a8b1909562b5454d87cf136a2a6435785ad01fe011c4ab80951012013415a83d901ee022c56682ef05e211dc29183dd07b503fe6a28115015e22e451a86bd04de0cc412185cd1abe27444a18759151a186407f411599ee34d42fe8b2d06ea051c64086ab15321abc2d68b19095628bc6b387eb0ffa03fc3ac894313a21b041378331048617346af8763146903fe1ba8a8d19720f2c07f82f70256122204accf7008e255c66782b512a6020c5968375028e31ac0168a2f009a2b945aa82c50c721ea46b385fd009234d44c38b190fd21fc42558ad51536242457f87fd07be320435587cf136a2a6435785ad022a02342a48105146a0254484886910da21bc3e086330f1e053204acd450d7a09bc19882430b9a357c4e889430eb22a3465c81ff079603e417b8489012a1cd208ac90908ae1e3c0a6863310ce21ac3dc40ff879603e628c88928107011c016895d02de130c4ab898d161e2bb40a4853d0bba099c1ed873f089a015c1ec86a680af0ad40268a73069200dc03281d700ae0f5c1ea835312d20f4c38f40579172261a023c9530c7225640238aff0605011e572823116aa0b1424c87a9005a256456a81950bc620244a9863918fe359c2fe80491a6a25746a384d502de011c65c8cf7060616343fa8a310be631ac3fd814712ae333c5dc85a7065e26d429986af0b5a1af402b8759128627446af85cd073a0cc41218a450106099445a81f716d634e448c89110bba20f42bd845119ae0d442e18a6e819721941128ab280af2a3410285c2808f01244ae89591012261c4a986390a320f341728957056a052429e83bd042a0342001c2d50b5a335c175894313a21b041da826f1ab20cc4443824300060cfa016c6ff005a17bc4b2402d81fe19c44ad8049005a011c297805712b2032c11c830f092a0544026895b05ca0f34246889307b601f423b8144819716f45978957056a0edc07c405792b619c429782e5079a202458181fb047212540dd842f091a19cc02b889300fa0e943cf80ca810715fc16340478562257407f86710c72255c0a4808307fa0f8c31582d702fa011c0fb88748107255c1588b2f12ba256c01682e5079a03fc3388115076e05dc4ae84c3089e006c041417781b6168442f85d70942129408b411592b625640bb8519022905de4ac80ff0c72255c024895b05ca0f340bb8114822f0edc4ae84c3009a036c2d085430a6e15040da8446822b25744ab81490c720ac40248b2f12b60f3407f87e10b5e0b1c08b811482ef25740a482b1165e256c0fc853d04961f842d783bd058e045e0fb8176817b02cc4ad83bf0ed502660bc80b312b60fe41df8769103d020e0548116807b13ac06d402d81fe19c44ad80bd007a020c4ab8b2f056a05fc25d8099009a12ec28b85bd03fe00b431381cb0fd106fe046875a837717c40dd4083807a02f425d80ff0ce208e44ad895d12ae0ad40a4847702fe06fc2598a6903a622e40eb866907b20f5404687490105074e1db844f12ba013406d85a104ce150c29b844703a606d617a81b4807b03fc4ac887f0db6255c15a89591012261c4ad83cd06de006400f802104ea01f4081870f0452035402782cb007a)) (q (ReplayFast.packedGroup 6 0x1f1a05dc30504a20012039c007101a003c032802900e6058c0b088370e4e15ac05d866680e700ac003800f19ee01044ab880d03f21f9403282ab00ae02cc0148be300e617441318273017a02742c140bd8ba215cc1648ab504c609cc0468145145220343908d6706ea17f46678b55017a22b425580c919720efc1e6807d00da0e8407c40c998d604d421f83330ba629642678c81136a2a643578d350b5a2a343ac8943009234e441e8cd719861df41828b6b0c5902f61648a1080e7001c40680730bd21fa2039c00f005601044ab8007101a0194155805704c609cc05e803b00e6160a05ec007005601044ab880d001e07e43f2806504c609cc0148c6b026a015c1ba882519021aac2a387cd028a28a4390843f19ee359c05985fd199e2f8c5aa83330ba629644da8a990d5e00b445684ab1a6a16b403e8cb9151a1d644a180491a7220f466b8cc30efa0c145b5862c81771e3c4df409d807601ca03ec3bf079a01f4017402d84c6184416485730c1e2c5c01688c301f501ce254809c8083003c003880d14e5003e015874712b6015c0158957055607e40078519017a02cc1e682e5019212ac1e8807307120e2c1df881f07ba0fbc020814309d229f42db83a3074a02ec19d407392b60b941e685190ed201cc45f83ef0b6d032606580570166255c4ad8b0909e61c041df40bb8176032414040cb92b600ac02b80b312ae07e43f282ab0052010413e89410302226205ec02b12ae0aac4a98007101a00a445980990fd202bc22d40a79772174c0ad87c4801f00ac4ab805712b6254c01488ad000e033405983cd001e09cc05e83bf15ed003e4ad81f90fca032c17283cd016615442ab88ad05562034088816102ba000445087e90e1202f404c80af0bce004c0a1800f0546080c26380ff083e0cec06483f1014e13a43cd8546822320343d387e8819b00a401581f9055609f404c40cb9046203433f87530bd21fa2053c95b079a146417283f1067a0e941c483c107ba099a04cc17f03022842041c02701b101962f687e88053020c2a885571376001c406805712ba130c1f189570556052429e847f0bba2aa42ca808d00ca015c4ab82ab010626ec4ae84c307c602640144065808a257408882f512ae29cc3df87cd02ea00dc03281d70e920f2414b83530e3d027605780b10b3a1fb424482db163d020e0f680ad00561f9a02bc00700ae256446285630bf6173a02bc02b015a001c4ac881700ae255c04e83030bf61fc43fe883312ae25744dd8ab3011214f40a480a7056209b440f83e301a216542d08082813b255c01580571066256c1e6895d0a7a02b40c0817902fa09b41df809c8137263c16340978bd2173a02bc02b056202b4236404182f2080413e400780560ac40568007051e0a02016c7fb0dce18ba003c02b0e8e254c01681470ab606040a68c6b026a2f8c5728b55058a08c42e98a59099e2ee44ab804106ea05f40bc80cd19ee359c2a885570bfa333c08c87a9142222b469a80570a86246c0658cb90a661abc2d680971226246c4918953115a34d45728b55058a08c42e98a591772255c67b8d670bfa333c3fa88c50eaa06441ef80070e66219422f816c812f32044da8a8d0eb2250c0248d39107a335c66181910ef9015e015874712a6051c2ad8181005a28444568d3509560534635813517c62b945aa82c50462174c52c84cf0082255c59d817d02f203342ab89bb0bfa046402680ad0f52015c04b810b02420bd40828107146a026c1ec8339091218741f7877305b60d9c25889e30919026e69a802b19ee03342fe8ccf00820dd4635813517c62b943a38b55058a08c42e98a59099e32044da8a990d5e16b44ab8b3b1772156c6b385510aae26ec0168119009a0ac43d4845703220234639877d156601546a287590d7a250c4e88d5f0b9a0e74198824309ea13ac271809b048a0e8c2a582e102aa0de4217416d8eb20eb2065c3bf03fe1f1a04bc02b0e8e254c0a3855b030200b450888ad1a6a33dc06685fd199e01041ba814d18d604d45f18ae516aa0b1411885d314b2133c64089b515321abc2d688a7116212ac4ab8b3b02fa05e42a88557009a02b43d487c90f9618941bb809707b2105c19c88b9000e05b204bc9530ab628444568d3515ca2d5416282310ba629645dc8957029a31ac67b8d670fe22b540c8857d0efa1ccc661875919ae250c41e83071a720c24229835b0db22dac04b405795ca2d5416282310ba629645dc895719ee359c667895310121ca44628b030b561fc40c8875d07be15f463980cb0a66135c6a286af0b5a015a0b6c4890c3a0fbc16d83670bb612342878370829b22cc55e407d879a01dc03e80f989120fbc07c414780560ac4056846c828b23f441a867511dd04861588925125a0f644db40fb81f6254a016c04100560ac4056828f050205f40bc802d12ad03ee1b286e508de18d2016c95d07c6130c2278b0f0059010601582b1015a05b463f80cd005605144ac8b1518d62f8c57282310e8e2d5416284990f522b540ca85e314b226d409a832f10121fc43fe85fd199e26ec4a982b1015a09b44ab8bb9032204fc63986af191201043ac8235024232e42be8a55057614fc2c985c28083255c05689590ab620243f887fd04da03440c083030bfa333c67b8d6713760ac44a1838f00822b3c4628b050e5204941ef80fb1a6a) (q (ReplayFast.packedGroup 6 0x11e40f081bd011a091c33b8d4705a60f844ea84d51ace0f7c26484d916d60bd4316802d00ba0c9c6358d350ba6095c52c832f19ee256426584ad0f9615f405d853300a101764eb890b14a60b2202dc95d004e0ff401583e507ce1674001895702920aa42a182ab08b62c240d8805f103d015e1b989ce80ab20ac4eb402792ae00ac013883280a331fc667805a808f2b943d4819e806b0ac432a4027800601dc4ab85fd12be333c02b817916aa029c23d895d004e130c2278035105621040238051003601141b98055079e297c054881f0912054a02ac01b006e0dcc38f848900fa02a2028c00312be03c41ba8ccf0bfa11ec01a882b1082011c64086ab1a6a33dc4ab80a712ba130c227802b02fa23f4036814909aa351c635817f1ace26ac5f1851d00a2150c42f82770cee026c5728b3b1536015456a87a9058a16843e78305088626d43be82f505e22a64277810b103e0cb419c8cc307b215f43f840518006029c4ae84c312be255c015851d0a8214dc42f86770136046459d80ad05061684150829305160dc44a781d30549011e69a8cf712ae000c053895d0986113c26a8d4712be03c4635802b02fe359c4d58be3015a02d44718ad519722b9454d805506661ea43e78305099e1ccc2998046806b000c4ab80a712ba130c0be895f11fa01b40a489ab0552288433d81bd05e2022c40f40278006029c4ae84d51a8e01dc4af847b1772255c2fe8ccf00ae03c4635802b02fe359c5aa8be312b231fc04e80271056210469a8cf711c62b9454d8ad50f520b143e78191065e26d409f86af0b5a1af413d833104f217346af89d112861d645b58034804f255c4ae81490006257c47e89ab030205fc0f08a21113207dc0de84ab0a3a26ac013803700a20b6c40f805d01a902761e784ac80ef000c0538d4712ba257c65d895b199e015c0788c6b005605fc6b38b5505a62f8c04e837509aa33dc03b882b1082210c69a80bd12ae02d464086ab0a6602ac1ca8ce30d5e16b435e827b066209e42e68d5f13a2250c3ac8a8d136a296419985d28157000c4af8843108220ac053895b05ca0f344d5817900fa2574261844f167602b405584a50942045c00d87f70152122205ec95b11ca207c38e8956816b000c053895d0292130c22782e512be0f344d58181015a238c59d80b512ba130c252847509421dd408b816b0fee22e41a9867a816b0f4405582670b42149c22184b9022e0d3412c40ab87a2121203bc95d0986256c17283cd02fa26ac001895f0552150c33d895705e205240fa881f01be06f428e807700be0f442068678814f257c41a8392813b256c172800312be0f344d5818102fe254c4ac8b03015a2574147852d010210dc3f780530602023c2d0809d1056201421486910d0e0864108881b0acd02764eb889909561a6202dcc73046a322416a832d0b5a330c35e8a5504f607340b88331021e0dfa028c0370676014402d405792a622cc0c0817f0006257c508895d1136132411b88430aee027402b87f912ae02d40a480a7167629cc1ec88b906721684055881e80af0274001895f199e254c459802b030205fc508895d13ea13546a3889b099234d411b88430aee359c5aa82d317c632ec02b8c8112ae113c67b807d15aa2b9459d82bd06661ea408e8499032a0a9c2f18a59047e2c9c2998bb9060a06741968cc30f862dac17d40ab85e2110a053c7a70fe501f63d3896480af32ec04e800312be333c4a988b3005606040bf8a1112ba27d426a8d471136132469a8237108615dc1598d6713562d541698be3015a23044648b6b00fa015c193849912ae2ee40538257089e296467b88e315ca015456a87a9060a0bec2738c750a6613fc023c6af008d02764ac8b15005606044a988b30006257c159817f1136256446088c900fa2d541698b6b046e015c1938499054e31fc6678a1112ba27d426a8d471a6a210c2bb8d6717c632ec67b88e315ca2b543d481950bc6296411f832f0a661abc2d686bd04f60cc413c85cd1abe27444a18759033a255c0b48bb880fb254c4b5840b0156195c2cc407384f20cc2036c95f03de07d4561856680af2d54316405596fa04740d3870e8093144c2af40418fa224a443e402d92e61d4a014c0ad093d003e2008332800f359c2e640038056000c3a389528007001c007880d005201cc5018003106e199433387e90f1e17e42a34003800e203400185e90fd1000e01480730a86001c015804112ae203400781f90fca019451482ab00ae0dd40598ccf04c609cc0018007005601044ab880d001e07e43f2806504c609cc0148073123633dc15580570166333c5f1802d013a160a016c6250f9a31ac09a83750ae60b2455a8c810d56098c139843f1ace17f45aa802d066622b425585d31a6a01f452c8cb9136a14cc54686af0eb216b44a180491a7220f466b8cc30efa0c145b5862c8007151c0468aa9037a09146a2813d00062d5404e8582800702346358135101a01942b982c9156a3204355826304e6246c2a1843f19ee359c2fe8be30666174c52c89b515321abc05e88ad1a6a000c5b5862c800702ec639877d00aa01b400140bd98d615cc1648ab519022f8c21f83330ba629644da826304e6150c6b38b1710b62dac6ac862d017631cc3be80550eb2250c1c786bd04de0cc412185cd1abe299c41e8cd700db330c65c83bf00da) (ReplayFast.packedGroup 6 0x2584298812d004204040028a890eb905164ae82ef023a2cf44ab412d84fe0a3c5868acb12ad0036006801506b900ae4a8802b0eae255208ac0af0bde1f9a04cc17f051100ae4ac802b079e024e40487f080570444071895112b202b40f6828f101200ac04b806512aa16e43d6849e805725440018ba30126256456a843f059e2c5463585fd0222038c0568be303da0a3c67b8ae50f52034c06886c7028a296408a891513ce32e46678ac112aa127c2c2812d030202645aa80bd00aa351c11a8b6b07d600aa08ac26712aa2564088895101c602b40f6828f093e060440f87ad013228341fe895d05da16a44ab40e392aa22b44a8874712a5024e4aa8951015a256c4a883cd00060a3c4f3808103da147c08889590a16024c0a181dc812715442ab895b12a20f34001828f13ce02040f689cd12ce147c1c484e909e6163c31b832904c6254c1df80e305be2c1404983a512ba23a4257811482870eac0298085102504464a88959052e050c404847702220a3c4ad808115ea0882088c111113220b446687e882871b4c0a1429792a225644aa86ef04261e3437f429387461ffa146c03b0e0e20520abc65304ad04c60ab813108510a2e4af86850c5509ae4ab856f17722e8c11882cf02be09aa141c6c7028909fe0018950814b35140e4409f813e029213ecc6b06ea04d4355427b83d6227412d4277851e254c40a819884eb2a340e5426f83c20a1a036ca5918fe26d40368a8d100e194a136c9b5039909ae162858884d332e40e6426580ea014a131c63700a607ac035826684431c1406740a5814a088212cc1e10d7507a60f489f884af2a7c4d8419792a60a642558af5032d0946199874300062e8a069c07b0206034a125c9950199092628d88da82af028c5a1414f81020a6c29582268277053c0ab813a848b29041ba878a83972b040e5423d815e0c0a116c7fd095908a63fe87ea842b17ac3f081da83f329040b8c375147d043e4da895d09aa351c3bd810f02e2071a087c9b51976257426a8d47033a043a0e6cac1151a0852087c77b02d207e42d681cd021e084209dc13b12d1000e0018954844b034442e80ca843f031416d87a2843b2b0439982158b5a1d6410a42198b5a08564a1821192ba351c26a819a83f32a340fc41c78f1605ac0d381c6812b00ec25482e10129083657f830280930f4c25285510091081e001895484070f443714201820a08020c8ccd71972256c67b816905d616b44a1805113a220f43608ce319ca247c0bb87d903220cc2100c03706e628620fcc16b147e07e20fec90504c107e605581c683eb20243fc87f080b7257c2ad828f09c207b402d827e83b707ec21841ab8d56133c0c781ab04d21e82005c2fd001506560b38194839306743bd8169147e335c175838d0391075e32981d38dc2171c24e402b9972017466b82eb005601420d3c759015617f40d3405192860142015ccb90055072e3ac81c680a30e3c028415b98fe2564520815a83770c1c19b81ba838f16b44a1819a837705dc0c48243066101ce0e383371a8a0d6426a80728327087c10e418b8f1605b40c585ad19761af42fe819280a301440dd41c9907a0e3c0e3ca670d8205d419882790312243c00341bf864a1ba20ddcd35036905862fe8160833727441838072805706ec0cd802a836b0cdc1ac8177036a0cc20c8c3770321017663f805c80e705d40c48072837732e44ad883d0b1600ae63f802b12b106d61218189000e13546a2876e835f255c0fc82ab1551056e3c58a6502b5062e3c58a3f02d602ac0c541a7997628fa0cfc2ef02a906560c089d712a505ae667816a831716b44a1818a80a3299c36081770662090c028818883271d640bb894303260cc20c5c9d1060e062c0c483fe832727440c8c189048500d64aa81790069003e21f800f12a906364aa82310bed001e6b080068317357c13541899abe001a0c2cc7509ad060e6b38a4482ef359c13741759ace09ea0b7cd67073d05b654c82d482d713e416a41698a660b520b1ca990d5d058627c86b082bb29242f1415b8d9a13f20a9c6cd1989053652a8cc481eb03d44af4147847e0cba0a2ca5904760cba0a1c8090fd1043e0878942827f147c0f383e301dd03c6257838501e104f624a83130d3504864af8831094d04661e18954822f257c08b862a821f043c3ac4117941e159a085c83d1242042a088c82f0d71042e36e8a8a81571cc4175406f8266146c03780ab146d03fe3cb866481f7253c4d040f987c20dea07ac4cd0ad103c622584a103b503564ac82f1061a0b02066c4950c25032e56e895881931684224826680c725640268acd00c626f205ecba316aa067c4c989b0816b0734174403982ce0a3409984a9007202d2054c55b015102ee55587b8816b0a34099851b03da0fbc51d806f01572ae409885ff085102a61f48596814f13644ea843c813b049c4d0409b86ae0d5407a407787c607b428d8133051a01da04ac6a9067501de037809480db31fc4ac8a59136a071c4c981ae80bb081c661405b87120e2c0c2402d9abe00b2028c4d5126100ae41e8ae7123e1b5c36c40038056000c0b38957055602b422d402d860e0e6a013c4330869000e0138003014d009e001802707fa00b44ab82a9055625740a480b305ad00b60138b5512a6000c0158be312ae016c155895f11fa0ff44ae8a210292)))) (q (q (ReplayFast.packedGroup 6 0x247428a8acf015a025c08a895d058e155c27584f5029207dc0c3873f11d203a4020406580ca254a005c00b075502ee4aa875712a10236026808d01120e8c54480ba8087221402185b5069602fa0d6c00312a102fe05f85448353146c00180fb167a0c844ce418d87e612540e840d3932a034a08bc003167a1682089c01f00360b6c06640eb83de079c4d981e512be0bcc4ae8951022e12d415a81a9031a17cc3798ac9158a256c2988a05079a268c2d983f701d6044a0d4c1e703de0bcc4ae875f029225440f281e30606256401f89a304b506964ae803f03a9048609087c10a620b0a0cdc2e10702176a0cbc95f086225820c7c3f711d106362f88480828702bc0a0c105114903fe07f87c081a7034449580d2823b07bc0a0411b8032007c010806081f70a3c210842305b607ac540825a816f05fc0c0816700aa254a04cc8ad032d01b64ad83bf13b90016002895480cb09244a9822f04ed009e0f089568017046c0ee400982860772002cb0d122a1d346678cf704fe02644a8828f16d62e8c17e877716aa254c5bf8b7d03b20474010818f146a26c403282b1015a1b1c004895b19760204171800b12b23204026802712be02dc48d8835144a04b411b8c6b04fa0f341d187ef021a04e41d983b900da1ddc4a98005122a2c3403183d90eba21b41ef406d9a8a03ec2038d35039601b454640fb81f611ac4d388ad134103ee4ac836107ae015407d40b7816e07844ab40b780162564586811d004e320413f809912a200244ad808119762e8c5b582fd00ca1b1c3bb89531362063c48a874d199e33dc1478b55025a02dc1fe8407046e34d4635827d00da073205bc14512ad01b64da8ad5008e2a7a013c00b12b20474004895b05c609fc4a8828f010207a4296895112b60f344a8895b01020e9c05983be80170474004895b05c614b43bb89530042001404c8951161a002c57788c515d62c144af83fd03da04b444d84ab0b6e0f343f7400b961a0474010895d0b422024004895b05c614b44a880810eee254c00283cd0fde0cf4086806d04fe2e8c5b582fd00ca1b1c005877712a6047401089b116aa02644a88ad5008e2a7c11f800912b60b8c1e687ef021a2c344ae85a1197602b4158818f122a1d346678cf7051e2df401383fd108621040d488a308b6255a013c3df0992255c5dc826f0292095411b8a7b18d6139c25f89d70d02009a036c95f00da1d0414d40279a6a0732004c06505622b9413f877712a6047401089b1161a24543a68ccf19ee02644a8828f16fa2dfc32f865d16aa2e8c0e7865916d6104c004895f004e20241818b1501261fd45818c6b0ff62b544ae8957177209ac09a84bd008e09542d08149099e27fc49e87c114f6023469a82f5043a06c43148a210ace0ff40d482b8804f00244af877712a619745bf8b7d039e104c5b5806515ca0634158827f023a00844d88b0d146a063c48a874d199e33dc04c89510cbe2d545d1865912b2320405b85bd164a289414286c5106a23c447a812d18d609f469a841708ae1cdc0468bb904d61d0c4da81630b5a066c01085a110da009c0d9889e833735140cd89430eb22a343c586290ef61fb44c986d117c502de48a811d004225641d1809912a202cc1708065009a3204004895f04fe2e8c5b582fd0d8e02b4158877712a626c40c78b0d0e9a333c67b8b5512ba19f42d084c305de018c06580d506160f6424481eb14e61a3c03a8471025a31ac13e8ad501ca015402380b71a6a2a7c1cc89b504d10026032809912a202b40d28959161a0474010877712a619745bf8b7d039e104c0ef81d9035a01b41ec89250212200c40581ed025a0ac432c89150092018c4ae81bd12b2155c0048956837b25a41578755142106b64a880ad05620234129892d0eb604241eb804912d106960f6877712a619745bf8b7d039e104c4a88065015a0ac408e8021000a0a3c0ef8b0d10120124036808d0e82094c0de8957035a06942a4872f0aae2152036c4570f7e1ef44ae82f50a86168414d40658eee254c08e8021000a25445be8b7f0cbe19740e78659161a20342e5828912b20194209837d0c8e024c3fa854705ea150c3fd895d097a168414d895e80cb02645868b7f16fa073c3bb89530cba254408e8021000a0a244ac809718fe172c4068a35031e24543a68ccf19ee2dac13f8ba305fa2d544ad8cbb010214b417180650d260f345f187ef067a003c316823b021a04e426585470f7a1b1c355872312ba351c2a182c90b021c241fe83e31a6a1d4c0e58c6b00d90a6e1f185808513008414485cb101a104c1be85470f7a0bd44ae85430b42130c26c814912ad0a264ad82e30a5a02042e5880d12ae0f343f7833d021a04e42a387bd12ba150c367411d92a2047414780ad13290a164a888b3142204b45124281815e17bc14041a9834a06a4221425983c2255a0d9c4ab133d05164ae84c3089d04b631c81b3005104063fc87f081a7125437140bf958e0f6a014c28f0051026605f8951051e255c0f08098817f05fc2ad848308fa257c0808951051e02b42568303079e255c1558259057216bc3f085bd058e034c4ae8507017d04064a8810112b215642a9827f16fe2df40ec81df051e0f544b4812d12b602042928956825b012c24089568203121c4ac82850ab611f4243827f12a2051417a895f0eee254c41a8a251236) (ReplayFast.packedGroup 6 0x256440487f1031a1e5429f851f03ce256409f81ad12a207fc0f3838912a2020414780c6827f06a409f820d12b906364ac880912a2020428f87f1079e0b941d240cf92b604040a080bf041a249c4628729121205440c68543019d02fe3f0895d07c602fc38a84c912aa16842ee40bf92ba06340e885a1095602fc44d415192b220240d681e7041a1d3c574851b02a20a54243819b04cd039650380e4827b080c4a840cf83262562058c67d07c204f2036c0b1002a1a2200bc011002e01b2009c0cf12a10036009800c83170a3c00189e682ef081c4a84175837a05dc0ba4071910a01c201ec1c7007a062a109c00304c50026004895080cf019c4a84117822e25420fdc28d12a106ce001827a80b700f402d4073836601ca01cc003007107e620a8950826304c44a841418282254203bc00300ed07de01e873a83e714f4510895e83d700f428241e9947224ea0efc00303d10776001893483b7000c49b419983da00f44a4417180061ed202ec17100b9056e122815a832f000c59e412380061a3207fc00312cd03d63948419030606d407a819701fd047e13f8123023e22a429881988243256c16f812083b3000c5d1843f059d055e5d18156822f257408b844683ab1af40bb8189037b06f419841cf96d609fc5d182fc8007000c4a841c1800625420dec279007a090a031c06312bd06ee031895e816f02dc4af4191807a064202ac05512bd06d60ed895e80a300f4028413f807a04fa0bbc03d02ed06ce01e81b4836300f40dd41a9807a0a420ccc4ed12bd0656567895e830707ec4af41799606257a0b9c73712bd05be268895e81df00f40774155940a257a0a8c03d096d05362b6895e81fb00f428440fb9082257a073c68512bd0346415895e814b210c4af409d8d06257a04ac43f02be0b3c13f8ba280c70274596803d12a202744ab80d101fa2564031803d0ec60f6407d85bc80c733dc1ba8c8104fa31ac15687a9015a2b945dc8259000600140a6802306da333c48d85fd0b7a2c94073895516d603ec04a83d915aa1fac5aa806306a218a413580a4829b255c001828f159614c459240fd807a027441a86b5123616fa068c03d101a03ec2de409d92ae00f44a8800312aa012c4ac80fd167a0ab426881e1049e0a3c59789a50ab2070404e86d10be617c41af409d9346125401e87eb04521fe4068825f04ce223c30382e10b6201d41a28621013903f607e814d0da20c0a0a6c03d042903f6187895881cf257c41a86d10b7d03260a484c315960a5401080c880e3096c03880e681f71b443f440cf851e01d405880ce81cb25440ca802881c7333c2fe8a3c81af028458340cb8102147c14787d3015a2c1a062c88501f900264ad8081001100f601e895b12a206b4584838b018a07b4040828f018f2b7c4fc825a817f13242ee8954812f025c06540bd825a255204bc019003a128a01ec03d12a9019e08181050dc500f64a881ad00ce019401e88b30956031c04b8049015a0a3c28d80b301760104170836d02a20d8c2448075126e0ca405e895106a60f5c072815503e6215427d86fa817b0ce44ab4041815a0a3c1ed89250d1e010205dc28f03da146c05e403d817607b406d803d113102f6098897d014100f60638067017606b40f680db12a202b4147851b07fa20d442088430262257405e8843108220d41fe80c7035a07b44a880ad051e146c181822d0426050c035803d12a902f603583a3017a2334531873d017e01d402985a30bbe226c37182ef09920c7c1b440bf906a25741fe8951015a146c05f84890256050440e40bf8746146c4a8821f0e3e1ffc01b80d6817b031c0d6851b017625440f6806707fa04c404b828f015a01ac1d18c81106a257426a8d4711ba34d4667800517c602fc3fe80bd146e2c2c3b640bf835a146c4a881ed00ce0ff409880c70746255441a895d07fa2544056828f03da013428584c301aa13ac05f40bd99ee25441e68cb90bfa0dd45d18ae504620b3c3d48ad504761aac56085ad0d7a1b1c52c8b55017a1c6437a8759128627440c4816f0662060c6ad876f107a335c51f81f90ef60fac6358b6914e60c742618a8881af294440e403d807a142a063c0bb12a206b403381ed01b602b4147851b12b208b4567895d00d605041f185a112561b8c255889b099225542ee895680cf02ec0f680db1056038c05d81ed01b62544033812900a9019e05d882b03da036c03384ab1131019e05d81ad03da036c0a689f5105623e44a880ad051e146c033897f02a2031c44c884f01ad019e05d81ad03da036c415895100aa226435b80fb00cd038e14b80e31131053605d81ad12a2122402a824912a50456173842314c1036e4a88955025a1bfa05fc28f12ba036c33e80be812f255c04b895481d30a3c4a981990252019412484a902e612240d4409792a20a3c37f8097015a09ba04bc0bb12a21bfc02a880d0fd2187c67b80bb130a17f466781ad0a3625441908b3d0b862f8c5d1843f059e057c52c8c6b012e32044da856f000a2ee415580af0b062d5412889930ef61e2c3ac8943131e0a3c140817903da045427a84f71a6a04d426781630b5a2564406848f104212ac074895d1a8a28a44e88b6b06ee06241ac862d02de1c0c1988a4f030605344c040e9851e10240e880bf84ca187204bc0bb131e0aac0d6851b12a20c84024828f03da)) (q (ReplayFast.packedGroup 6 0xae4a8828f12b206b428d800907c600ac13882491506254c20e88ad0dde0b2405f889b12aa13242ee8956808b00244a889550dfe01144ab407d83ea002203cc037020a01f4354807880fb02bc3e84079815a041401b87d080c302041e680d880bb1bfc4a8404f92b217c418140458c72013c067404199ae042a01ac16302da17f43c840299976333c0b4401792ae2ee4378401392ae2ee40028a470ade29ea004c9510132254c5aa80091a6a004c4ac8c7f002e255c5b581cf04fe2e8c2b78cf702f200a46358135199e2b54199862d0d8e00d43498ae5008e2ee40d587a904d6118453d810e806b073c13f8ba301322d540098959001200a400b83330d8e2dac3168ccf18d6254c0bc8cf718fe34d45f18005050629640eb810e8053004c4ac80170132254c0bc8cf704fe2e8c0e78b6b12ae31fc5aa8cbb0666044431681010d8e029407d8be314b2001414181d7046a1c6402e88e307d5005e4ad895101fe04ac5848017077e167431b401392a2256c0e080810a5a00a41e682e50fde004c00b8079006a07b41478027010a06cc2448292806b004c4a8818b12b5004e0e0895112b6004c4ab81e1069d004e00981e112ad004e0e089510052256c17283cd002601143f7852d01020a3c05680db01ae215c2558898802702644a981c1001225440148ccf12b60f3417287ef18d604d41ba8b5505a62e8c167852d010234d465d8cf701a2010404c81c112a200240148cf7061a333c4ad83cd05ca1fbc635813516aa0b4c5d182cf0a5a020469a8cbb002600d4406861f12e22f8c147833300a6084c363874d077629640a684cf12ae2ee4378821c806b01144ad802905ca25441e6809912a600d41e884ab017a226201ac09916aa254c0e0800912a2256c040852d00522c241e682e50fde034467b804507be0c441868ccf18d604d41ba8d3519761d3413383bb021a0a3c013859d0366017c01a886d0c460f640b9403581362552009c95112b60f3417287ef0a5a0204048809912a607044a88009005233dc02283df199e256c1e682e50fde31ac09a8b5505a62e8c167852d1a6a32ec03e880d0c3e09cc5f184890026255c5dc815f051e296419980370ade01843a184cf0e9a264c1dd80350439024606f809103b9037e4aa8951051e02644a981c112a200240148b0919ee01141ef830d199e256c1e682e50fde31ac09a8375010234d45aa8cbb13f21224442805f0b4600741dd874d0eb6026c1ec8034808325746a28179190202e44aa8b6b008205e46408cf705a607045d182cf12a2259430f80af17c6001414783330c5a014c363815703ae1d340e4404195ca0b1454886c706ea07044a880050082055c00e89b5146a1d3413a40d192a202440ee409b85a62e8c1678ae5058a1b1c00282b10136320405c8a9b039a025e0ab89b4808b2544147800907fa07044ad852d005224ec4ae892b079a0b943f7808112ae07840cb8a1f044e04f420884a1094a2554126819712ba0f3415581450292025c13380df008a050c09d896501ed00a604c8953038225444ad808112aa00a4147895703c20d3c155819702220ff449d895d028a130c0a48267015a0094068411192a20a3c11b80ad04dd040604f876680d316b4034402992aa2544059802881a302ac110405d8012290402e409792ba052411980de804f0a3c0ef400992a2255400480d10132254c4568899004e04b201ac86d02e5002e23280968013256c09f800b12b625440c5828f03da11dc4aa827f0a3e02644a98639115a00240888101142200d44ae413f879a2542080c95107160e2430e40bf918a1712055c3d9101a22e2014c95b01020a3c0ef83bf1611002e014895b02ee147c4a8808103da0f341d4800b019500a64ad895512a207b41c4838b103e00a2034c97703a9017669a8cbb00ba01a204fc0fb014a2334021409988aa256a044c89b141a2a7452d404380862552016cc6b149e054c66b82cd12862744016810b0edd01a60b580ab0431015657287a90371010e1818959009a255c0f082b100860f643f4404380d2254c001804312a22d541698ba3059e0a9c18180551a6a1fa40af880d15ca03dc135808b047e2c9c1478089199e010c4a8806912a6000c31c830312b2026449d80630832225c4ad84c901020d3c4fc8489011902664ac837512a233dc640895d0132256c65c87d50bfa31ac136409992b202041a789f909120682043c95905de0db41b040558c720152021c951060625640258003010e010c0f787e912ae256c4ac84bb061e2a241a783a2808716f44ae800306062564025895b0a5a0a3c0438081112a1fa416582b112ae0f6407b89590976052404583ed0c4e2adc0bd8043013e0712047c95906322662043c61f06062564010801f008101a64a8806908aa256a034c03b12aa09fc14c8cf700d2039c3f583cf12ae15bc5dc87e9060625641ba8ba319021f54635827d15aa025466785fd0c3e2b9415a87a908aa177c08c8cb90e862a7c4da808701a2251449e8ac50f6e085c320809900962262043cd350dfe012c0dd81cc80d316f44ab830312b22bf44ae404f92b220241818b010f9a02bc29f80bf00d2023c0488101010e013c2a489548203079c4ae8ad912a902fe4ac8303015e28c41e78809020205042f9895102a202fa067c95910121fc41e787e9015e17cc4a88343019e) (q (ReplayFast.packedGroup 6 0x25441e68081008e0054008831500620d1c09380c4802b001c00983e906f604ac17284951342146c5708951079a020402383bf005e04e4013801500e1009e4a883cd000e004c1f4837b02560efc024895905ca146c570849504b60c4c00983e9008e06b428d89510b1a0b440348956800f25440288081004e001c31b83be800f06b45d1895103da1e1c5aa82d3059e2f8c002804f005625745b589f704761b1c52c8955050a31ac26782e5079a02040c5851b008e34d401783b10b86001c027802b12ba06b44a881ed00a20b941e68081008e146c4628058800f320431681d7000d016606d80d702720222028c0ad12a1013e4a88081004e146c1f4819900b60e242ce404992a22c244a881ad0092020402383890716031a024c9510102011c0f8804915be0efa024cb0912a1011e14789508077256401b804f036900de20c8809051603d2019c0a712b9004e023801300ea01b44a881ad005609244ae82990266146c01b89550dfe00ec11784a902ca04bc480826705c2282c0f4842515d6049c0198958808f33dc00980751a6a00244a880590086257436885ef035a2b5402f8ae51746255c5dc809501021ea42b782b7197204643a18a9f12aa2dac57e805d04aa051c03b8ccf14f631ac2fe821c808b002466785fd0395004e03a8d3500da00244a8895316aa07045d1807718d604d403d85c300262574015804515ca2b544ab8bb90f5209ac02384610ade133c53d84bf19ee012467b8b5512a6070403a801312ba00ac021804515ca09ac03b8c6b12ae15bc4a88ba315aa011c3d48bb908c229ec25f8135099e002404f86d10a0601b403d85c31a6a333c2fe8a310c520732024cc810ef601843c585fd0b5a08444a18ccf0eb1004e00989530c722bfc181401392a607045b5807718d62e8c5aa82d3190200144fb80490ef618b432980128093254c03b8951009207045d18b5505a60b3c5b5800513ee1b1c02c8cf700da01ec6358135017232040158d450b86002466785fd0c5a055c4da80610f161d6402880e3147e32e41e680788093254c0e08ba316aa0b4c1678b6b000a27dc363805919ee01b403b8c6b026a01ec05c8c8100ea00ac6a28d35146a333c3168097009101ee4a981c100ea01ec02c851b00fa2bac1fe81ed026101f60e0807500f601644a8895512b202cc05d407b838225444ae802b0086027c3688a1712ae096414a4077806e0404015895c80eb255403a8077115a2c64015895c80ef1bfc4a840758012010c36886f680db2544081828f08ee24a202fc009013e252c4a8809f142e017c4ab406983ce046a02cc9550012254403186fe806f00240e1803700b1019e2fe865a806b333c01a40618f16058202fc133053225ec445405992aa0afc50888b30dfe2542024c0090b8617f40b1878b00d1001e6358006808b17bc02140398006092401c400792a202b40158d45001217f46678cf7000607b414789b5006a16b43bd878b0eb2250c4e881d50d82355c6ac817508d2119c00383db0ede038c51f8cb9010203fc1e689f901960184201802f006207ac27481f6806f00242f88a5c805707b41f18045040a00ac28d8951051e012403b805f015a036c01b8103020a019c40e84ab138a04ac04281db00ea030c06084890e3e01f444d84c9044900de4aa803712a202b41478994806f021c02c8951015a0f8c28d8077008a08140158267006e080407880dd00da113446c87d080db2544056828f0852085c19440598056013433e84c312a20f8c28d807700be011410281db00f601d4133848900da016401b82f100fa1c7c347836a810f021c4aa82b1030d015667b8ccf001217f40d68ba305a60b3c363829f047e254402a84e7158216b457287330eb2250c18381b102ea038c0c48a3f037e27443bd86a51a8e32041068be2810f00741f18045040a146c010881d12a20a3c056821706510216033810702120f6c250819f12d101de0f685570a7203f202fc0490a3609740b8864303b5016626180d500d9011602281ad0a36254414781ed00b211dc304806b141a13244ab802b08ee06b44a883e30a7a03a45038823105a20bc0fe88cd01561fa202cc1ed12a20a3c022802b035a146c1f18059079e01dc4aa867d12ae06bc29e80ef00be0f1c0644077835a2544147802b0a360b6c2118a8312aa01b633e861c80b307b44a8828f008a00ac0d6851b00b201dc2ab80db1132275c255884d022a01b203bc95103da02b43f3895480db01244a981290492048c01d848904ba0d0202cc95103da0a3c02281ad0a36208c424884b0b360454111841f083a024c0d681ed01b6254428d828f1646076c05080ad009200ac1f180590aae1fc4044825d07b213242ed806b06520c44244810507b6098404384e901c201b202cc95103da1f9c4aa404580121c4c45587f9035a146c4a881f514e61fac1ec80af051e07b406d889b11321324424843906520c8c0508997020a0e5a015c00912b207d44a880ad12a200ac147895901260f3c0228b55007608bc09984a900ee07ec3e880590345011602281ed03b2256440480090bfa333c4a881ad005601941f182051a6a0a3c5f18c6b18fe146c5d18cf709aa1fa403585c30d8e0a0c52c89b5006a16b40488d4703aa27444a18759010902464ac880915d61ca4432812504361ee2042c333035a2e8c3c5877b002d) (ReplayFast.packedGroup 6 0x712b6002c0fa89510006002c0048001000e02b4008807512ba13546a38c6b026a076467b8cb917c625540098d350d8e296426787330089000e4a88957000202b40018ba3000a2f8c4aa8b6b0556003c22d81d702ce2d54316400b92aa255c0048027000232044ac8cf70012001c4ad8cb917c625746a3800b12a2255c4ae895900020f64006880d015a20cc19c881f01da2662006c3d9000220344a8895712ba130c3b18833063605f440f872505e2045a005c00b14e60764009827d1a6a135402288d50019004e4a889570556019422d401192ae2544147826f0c0500264ab895100021202003c95112ae0004240895112ae00044aa82ab000602040f0828f0c0e004c22d817d0032256400d800907b2203419c8007026d00264ab89510002000c14781e10102006c0cb8a35069e170c5f181cf02be29642b78ba317720adc11f800516d627b45aa82d313ee005c273801919021c6401a8ccf12aa0aac004801308b6019469a862d0e0629040ad8015066a33dc539802d128631ac6a3801100e5006e4a88957003225641478081002602ac38280528033255c4a8828f000602040f089ed12a62554009828705562024028870512ba052400c84c300360094041401b92a2255c4ae81970012000c04081e1051e27842d082e305de113c044803307fa1dd42a181f30f3a1f0200cc95112ae000400181e1069e065c2e18be3039e057c52c856f17462ee415b823f000a2dac147808113da2d5416989f7002e139c3168703030a254c028895d09aa351c66789550556004c22d80651a6a31fc5208cf70079004e0568950801702bc3f4400180022552003c951079a011a000c95712a2007c009800712b60204011895d096a002c4a8801f004625740a48013096a001c4ad83cd0102268c15a802903de202401088a300021c8c015801d00da150c0c783c480172564187802f0032006c2fa800a805f25444ac804d12ba234c0a484b504fe02044d182b503de00ac325859107ea023c178803f01aa053c1eb84470a6e028c115837080472544003895b079a020415a801f005200bc0f7802300e2015402f804f0482012429882e7049e0e942d580770776099c010c951000e256c04085f510121fa2003c013006200844ae801f005e001a018c9590095001e02f8007006d00860098031047a2544010801f0026268c01c801f0052004c469801d00c2233402140398056050402583cf12b2024a018c959009500ae4a88149056a07bc32589b9023a022c037825a8043007c0148001119a010a00fc951002600840158043015e17cc2f889a3003e07942d983f7006225440098043134600ac00f85b3015e020416c85f501d603e4104824a8063256c02c8113092a0b6c1ed8031041e0ca2018c2090416109a00fc0310056052402182b5015e007c4ac8021048e16440a083cf012500c62a180690071007e01581490026012c4ad803b003e010401882ab0b26078c0f281a48083004c3af885f0a6207e201dc9510026012c4ad80810042010c05785ef0bea052a015c03112b900864a880130056004c25a8149003a01744a8875f11d200841fe83cd00b6256a015c95d0056017424a82e10082004c025803a80831fbc11c8139134100ae4a883cd12b6018c37f402192a223a407983fd00b600ac2988041074a04e408684d8803b008400e82e10199011e4aa8023804625444ac8027008e1202011c02712a2256402684810096256c3f7802303c22544187849500ae12ec24082b5009a09fc1a7807904ce05643c2807a808f0b945a0402792a2004c419816712a601ac0c0823718d632045f1827f1746073c0028b6b087e27dc3638a59136a256413e8b5519ee00241ba80470c5a34d432981d30ef6009c3c585ad0012011c69a8b6b0c5a004c0028be31746333c033894300e60044381407b88ca03da03cc0710119008e4ac830f0046008408681b6804f1e2c013407792b601fc59f403b800e00ea022c007008900b6003802c80eb001c0ca4071800e1062021c0070085018e003806280df001c08f406d800e0482035c007127501a6003809e80cb001c05b4061800e288c4af405f800e06d202ec00705e5016e00382dc80b3001c5644055800e060a028c00702f1013e00389608093001c0b74047800e1b12020c00702a900e6003862a8063001c2de402f800e039a015c0070a0500a6003809c802328b4008400792a2255400381ed051e1d5c0568013005616144ae89531046039200acccf0029009e0b08028802b069c05a87588023054c020400d98d61cb2003c007035a01944a8400792aa001c3ab8950800f00344aa828518d6004c0f68005039e2dac5f180111012001c4ad8cb9008e06b428d89511a6a1fa457580ad0fe22b541fe8837107201ac3fe813111c6170c0a186c700de28d452c87a9025a2d5402a4011801a001c6678cb912a234d40d68ba312b232041ba801112b202a44aa4011802600ac5f18d4512aa2dac0e78005050a02cc635827d00722d54169862d13ee0574329825703ae06743bd8a3f03210036003895b12ba00ac4aa800d00962564008895c801b00ac4a8855b02fe0034058401180560fcc003895b008e146c51883030ffa02bc0694007800e004c024801100962552008c00700260fa41bd812b05ca12544d0851b15c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008840400004040001000000000000020044020000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008840400004040001000000000000020044020000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008840400004040001000000000000020044020000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 86, 90, 101, 156, 174, 182, 202, 210, 215, 219, 235, 250] 0x400080008840400004040001000000000000020044020000820000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
