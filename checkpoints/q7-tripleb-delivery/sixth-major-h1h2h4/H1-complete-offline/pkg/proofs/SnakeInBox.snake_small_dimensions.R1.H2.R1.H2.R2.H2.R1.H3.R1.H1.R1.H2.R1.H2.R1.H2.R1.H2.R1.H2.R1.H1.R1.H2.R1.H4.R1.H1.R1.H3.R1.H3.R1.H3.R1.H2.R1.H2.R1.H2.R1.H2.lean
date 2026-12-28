import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149862))) (.fork (.fork (leaf 0x101153) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcbd9031e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102159) (leaf 0x1308b0)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227c4e821) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b434)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x122814)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x103e00260)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a62d26e)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2744a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x114621440)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x10f195) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10615d) (leaf 0x109e0c416)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b8a6)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb7d68236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12263d272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d88a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x20220438841) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b124a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c71867)) (.fork (leaf 0xe21b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0d40e815)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x118629450)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61bc3582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc658523e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685508))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12789e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x108a0f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5d64234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x139842)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x102169) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x6704e)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x104147) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1422741081d)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105603262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11c63126e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc9d8c240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x115623444)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd8daa248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43d85d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb9d6c236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf4de2258)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4728ad)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x20238440861)) (.fork (leaf 0x1722644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1da1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x121892)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe65c5388)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0xf61bc35863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f80e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c436)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa25449815) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10760740c)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf8dea25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12689c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x131832)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11b62f26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd7da8248)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0xf21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12d8aa)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x13a2540e815)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13783e)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3a472865)) (.fork (leaf 0xf61ac2582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c436869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x10960b414)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12163b272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x73066)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfadee25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea39462865)) (.fork (leaf 0xe21b435865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xcad8e240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba354668c5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10d197) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1338b6)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43a86d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbd5732e4)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e1258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x121812)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c668cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762744c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc4d82302)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x107607262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf85e925a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdd5b3364)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0xe21bc3384f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122894)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e003fe)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c434831) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x115195) (leaf 0x151872))) (.fork (.fork (leaf 0x10815d) (leaf 0x10a60d264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf05d9256)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x20220430841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d82a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe75c738c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c6b8d3)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x118e2a26c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61ac3182b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d439855) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c437869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd5da4246)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1398c2)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x6a054)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12e8ac)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43b859) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xca58d240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133836)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba56d236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d80a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023fc778df)) (.fork (leaf 0x2022043c841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf55e3258)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10d613424)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcd593242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc6250)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11862926c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11f88e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x5b036)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf95eb25a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c5786f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0x101147) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce38c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd159b244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1a625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1318b2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43b875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11be3026e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x120890)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x17e2ec578ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ae0e264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x104a07) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb956b236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf75e725a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff3fc)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728e3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1378be)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0xea1cc32855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394568a5)) (.fork (leaf 0x13a2544681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436851) (leaf 0x141852))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd65a5348)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622bc1882f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x109e0c264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd2d9e33a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x106605262)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcb58f240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x130830)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1288a0)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x12581a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x110197) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbc5712e0)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125643484)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24b227dc2fb05fa0b2227cc4c10f0a13963d782d088b718d41d1845b0871138e48b84cd01220802270c5ed1046174226fc63b136218d226ec10702120b3a26dc8e311a6127a26cc7450e920b2a26bc091122d13063c082a30f0912f617a82f10591124e48b84cc890b0be417b82c888fb0dec1c084758e861f72239cdb11b810d1e1a38bf488e30d1c5f9446f868e2fc2236c34717dd11ae1a38bec8437086c584445f84362c1a228c21b160910fe10d8b02884f086c580433386662bea212c33315f1108e1998af6883b0ccc57a441b86662bca19bc33715b9106619b8ada882f0cdc56c4411866e2b5a205c33715a90f860058acc87bf0dac53d43dd86d629e21edc36b14ed0f661b58a7487970d0452c435186a229221dcc351148d0d5e1ab8a3a87070d5c51c433d94560e0c19e8a1c87670e0c50c43b1921e178a1c5c9130af50e26487856c852b244414a414b9222052a02bc91100ad00ee486803a870f17ac31c43598c7a177430d434d862a158c3a8855a868f2fa40008bea808703e402180fe867f01f403a4187830e187219dc61b132e186219bcad106362b4a199caef15e2051e48b814686572b7c4b08ae084372bf41908afe81eb2afc55e8959152903b60768aa88017002c55c8aa90436002c1af836b157203d45358a7b151a002c1b58341157203d455d8aa115462a545448a79070e29a210dca7f12ae2a0207acaa914c22544531400b871203d41b58a7d06be29bc1ac8a5f06a2293c10d8333066e0cec19f832b001636fc6de89de8017002c4f6432b865627ea19fc34714090cee19f8a12866f0cec5114333866628ca10dc34d148103d61b5835f06820d441ab8a91152629fc5408a7b14d629b45308a5b149228ec07a833d066e286c50e8a171416086c50440f5945603d4512438986d60d7c1a08aa5154e2a541c28a8d14f629b41c3ca5914a225345294385952a29fc4aa8a8087070e0c503830714110e0e19b8a0a86d729c418f8a7286bf0d041ac8a5c86830d7c1b58341067a0cdc5168a2f144e286c50e8a171416082c504436b86ae28f21afc35114950d661ac8357069a28fa1acc35114990d5e51a8003146d0d46521831514890d36199834114610cce19d833314410cee19f833b14210cfe1a3833f14050d1e1a3834d1b7a36ec4ee434d801627aa1a3c32b13f10d06199833d143d0cce19d8333141d0cee19f833b14010cfe19f83411b7636e44ed4341801627a219fc32b13ed0cf6199833714190cce19d833313fd0cee19d833d1b7236dc4ec433d8016279a19dc32b13e90cde19989fd066e0cec6da8db313a90cee00589e2866f0cac4f8433386660cdc6db8db513ad0cde00589e4866727cc195c91113dd002e48689e0801300244ca800a865300244c9800a864f00244c8800a864b00244c7800a864700244c2800a800f00244bb800a800b001449e80068643001449d8006863f001449c80068007001449b80068003000449a8002863700044998002862b00044988002860f0004497800285a3244c4878928859f244448689268597243c4898924859324344888922858f241c00542c19202002a156c8f700150aae450800a8553204c00542a79022002a152c713000d0a8e388800685431c2c003429f8e12001a14ec6e300050a6e370800285331b7c00142938dba000a13ec5f3000d09be2e6800284db171c001426b8b8a000a134c589000d099e2c3800684cb160c00342638b02001a12fc559000509762ab800284b7155400142498aa6000a123c551000508fe2a78006847b152c00342278a92001a112c547000d08862a28006843b150c003421b8a4e000a105c5250005080e0038523000907f60038521000907ee003851f000907b6003851d0009079e00385190009074600185170001072e00185150001070e0018513000106ce0018511000106c6001850f000106be001850d000106b6004850b0015068e0048509001506660048507001506562818008832313f4004418f89f600220c6c4f90011062e27280088313138c004418389c200220bcc4df001105de26e800882df11c4004416788de00220b2c46d00110586235800882bf0e2c004415d871200220adc387001105661c2800882af0e0c0044155855a00120a9c2ab000905461548004829f0a9c0024149854a00120a0c2a30009047e1508004823b0a7c002411b853a001208cc29b00090416137800081e709b400040db84d6000206bc267000103461328000819b098c00040c384ba0022060c25b001102fe0b08004814f057c00240a582b60012051c159000902860ab8004813f0554002409d82a6001204dc14f0009026608e8000812f046c000409582320002042c0a7000901ce051800480e30284002406d813e0012035c09d000901a604d800480cf02640024065812e0012031c09500090186039800080bf01c4000405d80da001202dc06b000901460338004809b018c002404b80c20012023c05f0009010e02e80048073016c002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe36191838c906f0c5403a4031860e00c20b1c32102c501be001806e886310c448f4435886a247a2e8c31b0ba108161028916840f081c48b4261800e0982104c209122d0b5616a8918887310e448f48358652241216ec2dd12310b4e1698918906722fc49048318012242a417c8b9124120b64608920902722f449048119176248224cc4991241203e18a855a90130024282441787f60ffc49543db8c86221c30c4357882e0d5c5638abf021e2af21abc80907b6201c1ab8a9b15060f64388871707720e0c39e83b3142a250450b480987b62a5454c8357100f29fc0588a808fef2ef435c8bba8fcb32ac3088cac8fbf1a6c4db869e8f831ad432b47bf85620adc16447bd817202dc16447b98fae270c3ee47b5967e19145a0439b87360b222a1c05d0096150a1c3c63d070d09f626f827d0c820b4221bc91f086e25fc21a473d8e7a28a2259c4b31b091ece2598d8287b70f6c55947178e2e2952388c71114c91e6e37d87fd0f011e660f0896303c90d961b286fb0f111dee09880bf03c51dd665587b119591dc636888070b7a03ea3b6c7f30c4e1f6438e82ca8ed30ae415987d88ecb2f3c3688bcc8ec72e845be8b8481bb037c4a980dc8e9b23c4477828d07d91d0636686988b0b168434c452b8d5a1a6a231c4631231140e0a283ea87c313ec25143dd922e082410083eb00ce0eba1e5c143122d0e1627e87dc86d71eb43d4892c86bf1d1c3a5850312410d0645e8746866f245c1068208866714c4397432b8b0a248216cc1350ce1086e16c891881db0c1c29540eb8ea21d3416540bb98b20bbc62d400b86561d0410d833306a22bb419b83dd0796002c1a0835f06d62b3455e8acf14fe0e140758a7f157a02ec52840eb94b229b40768a7f157a03ac53040ed94f629a453c8a8f154203b455a43cb87962a241f080f515390f761f080f507ba2a8455b800b159d1d0638a8b1686572cac594874116320caa3a0c35115d2109422f84198e2a2c521a8c4190e820f6c55b835107ba2a8a3a0cacb07b62ac45548ac9157e256c55e43db86a22a7c54e838506af0cf45424351867a0f2c545433d87b61d043b1835106ae1cf419e47638e2e295a3a0c71114cd1cf65128055144d1ce65ed800717b91cae60a8005182d1ca661182b918491c86673880719c9188e6aa84451aad12ce3118d81096635fa311c62312411c666d083291b450f7e6d480091b550f761e58a8f07be1c441af8a6a87970f7438c871707951c663888a688e2f29440448a528e2b2c2c3028b0c8e2724646048c07052108061008916846b2e4411a8b928e2329840498a628e1f1c743f9852f0e5d1c3618f82ce8e1724843a786da8e131be43c447078a6a187231ac5eb0c6d0a7e39887370a6e0a7c168423f8c6a09f411f82d08def1dfc4e4878684fb18cc13e86348dcf248445c89c9117d1b8e031806703bd1b86042807103bd127624e89208dbf013c16946dd837206ec16446db919e205c46046d79256092c10682068da7083c09681e4897312e410981e08d97050c10046c7837601d2362c44307320f3a35ec39307a20ebe1fa83f7059d0eb61d783ad05911aee48c82d9128a0b72359c7390e820b42355c6fb0fd21d3c46787808573247c15c89188d2b1e144df87868d2712bc1cb84a28cfb083c104409d8402081c04e867b84220b3a33ac2430d3519ce69c88731a75157e168855f09ca1e1a326c64d125919c60ef894903c51116222891e8cd704bc2a34669857210d2330c3f7025e0f4a32fc91f086e25f4218465d87ee04bc1ea405580aa246232dc65f0cba24b2293c7690a4d195e300866d0d3518c62a882cb0c021a82316c5970d6a17f4368869c8c571c6c16546278ece1c6c3ec460d8d6a1832311cd7f1b022352309c6b50d3518463df87b905a118362fe858d0d9a1a7216bc2d7123110ce40484328bf32d145ad4215972208545c945f78dda1e1a2fac7030be71e9c4d187a08be3247c1d184570b9914ce1cb85328bdf247c1d184590b99178e25b81e28bab18042e7c5d90ba110ce36a890a885f247c217898908651736217891e8b9735a41928d6a8b93176416545c79a7234ec43c887b05a1171612781028b870b4437a87888b7f201428845b7929e03f22dacc7d192516ce679832319e9162e6c5858a8b5b260424f45ab9232118416b45538aa636522c5c5531b251626436886b125914762fd85ed0a39161e1c885748b0b12844b984968b070a7c150872c8b03246423082d88af7198c2e8457592421334299414d88d205322b6c5970fb915762fe86c90c7e18e22acc63f0c8624b22abcd3907f234ea2aac6250c5a185a2a9cd8f064e36422a8c66f0cda0b2a2a7c7630ec20b2a2a6c6151366184a2a5c3e903fe0fb22a4c8e711da24b22a3c3d312f20f52299c921037a14ca2a2c7a5139a1e7a2a1c14508b2066a299c4b1093d14a6366869c8a4f1d9c165452592320b6c4bd82d685b70b6c48c44e7864e139a049c093122d148e24d89208a430f3c1eb80a507ea0b3a28fc5370c82187228ec31b0cd6175c2e8451b828a0f9228cc8d31175145e32b865d09c914562f686328a271c0c3ce45118f4a27043d1450f91de1d1c3ce450d8bf61382285c8cd111e2412284c82110460b2a283c8ef1241140e26684968a031ffc401892c899f133c48b44e58f56139227ec7eb0fca) (ReplayFast.packedGroup 6 0x2dbc5c24733923a247a398c731137a1cca4b2c563101d15a62b4878a92c314c4165495b80020b2a296c52d01d908f6397823d0e6d170e27c84e50ad2170a4acc4e505a21bd43c34957923e110c32f49558df623843c049518af2203a4a6c44f08751e6e470879a929702cc05a82c8928f08144b2820692830b2c49d80ec927b1ab42fe86a48d3f1a644da869e8a5f14bc076493b8c12181c16549398c1610c249bc16b059124d63018601059524ce29880ec9263158c470892e8b9f18042e7492f8df6242a494c81910360b2a493c6ef0dc9249616486dd0241248e3028612923b10c44b5843887370e641cd491b8392071c1644915847601ec06f491384ee09c20cfc3ab07520b220cec19d033e0b3a488c599101d0af615d82bd0591243e40e881f059509e613b827912171fa43c046c38bfa1ab4350450b8c12169434c43298fe20ca4361850a9213039c4a580e0920b050c1f248ff8106038a47ecd151a5d11be6838cdb08dd226e6588cc4910b1c4c650486f990e3282436cc87193521ae62f8c7490d3108c6244867986a3122394cc35189d0f661ec87288e731ce43944865972e2eaa431cb97176121862568b8090bf2dac5c0484b96d62e1a2e5c5cb16b5102e2058b36901b2c7c59b476588162cc239ecb1f16611cae38c886f198d1c6638a886d19651c56389886b19391c4e389886919111c4e36b886718ed1b5e235876518c111ae211872b1895108e36b83d9084611ac5ff46d78e2630da1ecc62307b221945e146238bb6218c5d645db8baa21845cc45d5895a217c5c144ad895a212c5b644ad8b961cf45ae44a792e612b448b84a70dad172e2138715168d109e205842716650cfe18a8013090a0cfa205c41b08162c820bac1750a5515fe30486cd0b3a1a622bdc60710360c6c2f685db0af515ce18d881f0cda17522b7c6c306521fe444788df120913de406857289eb23fc44d44d591fe15fa234c8fd0add00fe234803e850b135414241b789ee06da1b7c4f506dd0a0627a8280807b13d401e433d867a22121d9c33d155a0ecc38c8ac488370cf420d8623155d12ce2e584b290e321c425948798b9621e2483c87110f1240e69b8d46920334d46a348fb9a6e351247ccd351a8923de6878d2291eb343c69048f199a21b1a476cca9197d238e6538cbe91ab32a465e48cd994e32f2464cc7d1929231663f8c94917f315463548bd98ae31b245cc46d18810d1e5db8346916f2ee41a348ad971e2e8a451cb8d174522865c78ba4913f2d8c5bb489d96ca2de2005c00b16a5225e0058b50910b2ab420d433d910a0cf4543488595062a6a1efcd9907bd117e6cb83de884b36646ce44199b2e36721a8c35116750ee61a88b3880170d440058b3c86af0ee45914351910a106422f842506ae0d44575488587722c9a43dc3b916490f7e6cd83de8aa736342a944b39afa12ca43ccd7b09651ece6bc87b290e735dc3d945cb9aa6172a438cd510b951c5e6a787168e43353438b47119a961c42363cce30d8d11c667084708b67337c2d9872119d916ce2d98cfa90df32bc436cc9910d73214434cc7310cf31743b2cc470e571c4c619446d980a11b2228cc0308a110fe600843e8e532ff4211471388d61ca43958bfb0e26302a395c72b18311ca63948c26868f2f2c1a3441d978e1072208cbc508211ce65e083d888d721942358739177e1d945e847398e722f7a432cba910c72e54430cb7f10bf2da4425cb590e7b2d0c38acb2f084f102c58e441b95860eca205c7190e2a109c20d8ae31582102a38ac715161d1c66555862395062a5a1c1ca17070511ce50a838287bf11cc1ef87191b4d0f7e1ef8dae88e711cc31187191b49188e1ef8dac8b97172c6b386231ab9172e2e58d708e2f1c5c6b286231ab51c5e2e58d6e8e231c446b186231ab11c462e58d6c8d8f1b1c3908cf08d8f16cc67f447188e21c8467744718b6633f2237c46f0e4233aa237c5b319f111b6236846f0e26304a237c72b184111b63948c2e88a311442368713182111b63958c1e88a31ca4616443f887e11443898c0e88a31cac60e443f8e5230aa211c423087e1c4c606443f8e56306a211c72918510d1e1a384230eca2f62211c73917cd1076238841d0eca2f5a20ec73917c9104623784110eca2f52208c73917c50f6623683d90eca2f4a1ecc73917c10ee61dc845106ae2b9c21143b98e2a2c4a1d9c3b3087e10742088ae487671c54588438387b21c4438b83b907060ecc39e464d9abe118c6b04381870224622b2c7ad0f52193427243418962130c1a0409d813a245a09fc31501221b1a090c31b02e204fc090436586c2233c1b2455b862a15942ad46358c7a18d203ac31500f601d2383c6cd0b090e5618d83950252048236dc6410e0d19f618a80ab012201d22e7c31b0b9d19ae1fb866a8a1b1b6c4904505922e04e433e4433801210ca270c8ef11e2146c48b42578da2095a23bc31b09c1114e18d850c87f7114c19283fb05c611da1a6c5a30cca0d321bcc45d00120de42788504908f1f644d587e0893f05040a983d28937248424f8983093516de2db81008a3b208c28e40a9863e02a236cc49f1241125e24b8920894312844904007800e1b62372c0010dc920fe19288a2902b0c9c47d44ff865213fa1c5c0930715052e0a3814a84e3000413843238646205241cc31b0241))) (q (ReplayFast.packedGroup 6 0x81648b8209129e0812187c0490ee1062e51186c282bf049c0a8c23b03b903062cb87f30fb1025e060870502a21ab452580970869054606085a50636168c16585970b42169c527875b0d421b440a88a4f0d421b4406085a50636168c16585970b4e1d6c21a809902d6025c51182010316024c0af82cb0eb62344487895107ca0a4438d897682bf0f3c1ea830f029202fc16789bf0006013430880c302be1514288811c82a324144878151065d241609581df03ba0f3c1ea80c3061e052405f82cf09ba039401c80fd02ae25ca382c5a50636168c165875b116a245c295871b065e1b9437e812b079d14ae381870512090cbe38d892682a31c0c38283cb07c9047638283e48183293c06086670a55030606086b903ba025c21a40c1886a1f7c48b85fd0d3a02640608a230316083c08e832f14760bac48c411d859e04740a886ba949f181421a415f8702246402482d702be0bac4954a4d8cce1ab43ef4a4b84860772524c0a309b928f629d854c866f12242478421147a04ac41c40c18cce245c19b820d01820782523c24f122d29162fe852894771d6c3dc838112320b5c51c804914750cbe495815f02ae0cbc167891900920b5a521c7030e0a0fb2520c2cb0a121c0c38d86e4947f165c2d3810901cd28f60a18916947704741674a399232086c4a282dc946f205c51ac8ef118528ce50a8916946303f403280f8945f1694293495191de153c46142a581fe16dc0478049075d08f639b823d054a0b422cdc59b12a128b649084d30eb6204a1ffc4dd07fe28a2515c0df00d603824a6c43d1299028e0ee80a303c128a6085810d125524f6366893c85230a4448c4a27821e106a512c4b11381288e368820893d716dc4fc899f8fea0e041a187e08a5316842944977921e249a3c1c99f0f0523c62cb87de8d471634351476593d22cb41c18a950eca17e43da464d8c9a25da438c64d10e11ff63fe88f088df27ac3fe846e8e23193438845b38ffa16ca43dc9e910f51ce64ca8738884727a44ca83830846313a21fc995087d176e4f483830bb62ec2228c99508a122e64ca88b8877327a41dc435793d20d5a205c38313d2102a1a8c9e906a11c4e1c1899513d21c4c64d446b93d226541c1846a87b30e0c4ca89e907b121a61c189e9132a21a2430c9e9070621822eac9e90706175238ac383132a27a438a46d7870627a44ca86d718e928861c189e90ec9188e4f483830c45287e1c189e90bb62eaa2e5c9e90706172a213c9e90706109a20dc9e90706106a07ac9e9070603d2256c9e9070612b45c3489f8016227a44ec00b113922164f4899507062212483c64d120d12ce32684b290f3193443c47178c9a1c5a390c64d0e4123de4f588f691eb27ac47a44718ffa11c2363c7fd19a61b1a50ec9eb1a15286e4f58d0c8b2316442c982ca943324ac4b9843d07a90df6268845506fa094c2788808942f042401b80e6942b050c41c4a11859e0ebc13d83d0935f051410446db8596284437687808d1b08545cf45358db614d432089ae8d171a3434582d09427039449f80e2937b1e0c4de878494231d543ab82ca941f02bc07f4a0d8c3a26be4d786169417247c23081730b9928265c882331725281e14887a68b832afc2e08abc84cb1ebc13287a28d831b0430a4a059a7221fc69d4a03870627a421387b50bf1280611d80de93ff021c044878093fb1c744fdc7e90fb127e6070894901c927de040821103c927d634e86a10b3a15424f9cc4518d227c66268c31187127be4f587fd1a22311461d8c4d18d231ec6478ca3197233342388d0d1a3a279468c8d0b0b66332465a8c9f191631e44f3cc651862219a4f2c64d1a6626c448188790e42225e2a988730b16279a005c9e9112e27bc59689ed13ca002a4f7c3b9001527b60d08b1893d7247c680839d1a0527a656f813515c11936326891e93cf367c1ef49e586ae0d422cfc59f0a8224ca4f1c45707c92786186830901bd01160228033006122066228c4c90ff220443f82d0821f2afc0878abc85470fdc1fa83af09ba00cc48442a18b36167c165429f85421cdc14f82a30f41277e02789dd806a00c24edc5d70c29267e4cf878893b3222c2f0854c93af09dc4eac28d04e10a8615282a10f41273e25284a29393110c2184117822e1cda4d2c8ef1349270e17282ce9383133425149bf8c7a17741ac899b0c3902360468980936b10f449549b38c7a0b424d8cd410aad0ece37486e4867b34b469e40f5867a03d41d944738a7614e406f438388e614ec1c149ad98723132026c0e3009a037a0d0cb3f03422d02191c565064624b24d2c4e50be61444380857705a125ee1f3897b07d5243668c8d2c88bf02041d7427f8dfa243413f4229810208a43cc44198832117a4d1c4b10945266609983d484d31e241348780932f1bb43724891811e02a2398c53711221cc24bbcd270aae23e46988d4112ed1ff666a87fd19ad26565fb86fd17f125ce1f9897284cf1e9c133879c93271bec42149918a7603824c7c5d30ba1045e4cd8734822b2afc55e8115022e0b3a4c4c5d1059526166518cb8930301dc41b423f99723332112c1ed03ce089411f497f88ae10e2147c28f04e100fe01f803a82c3058449546f18de21b92113c615044e186a4bcc9ad0c2d25de48387210aa621cc20c858b08bd25ce1f8892a92d717ec2ff82ca923b) (q (ReplayFast.packedGroup 6 0x18fc3af8c711232013c2428c97190214046478327047d0a7e00f802109ba17f428f854d0c3614ec31e864301ca0c7c1688055003e008426e83810ebe245c1028a53011e051c18180ff0da21f0c37a86330f0e0b1c23183890ae2135427a838b1132216c14f42ed8b6e04045bd8069192e11ac4668c650ffa31e46228c910dae328c6468cb9193e333465a84711992286c2d988f7143a347c6a487f716ce361c51389e508de346444d8d110e260f042738a6684b31ff447a4257923e28ec099848b08f201cc031806b00ca26ac1c0801909de165c2d380ff020202041148a5301ce095c29d8025007e096211fc8cd0ffa23d411f82ec94cf0ba4519892a94cb13740714a63900a1f72530c7ed0fb9297e07f89450205018e031806703c1297665a8a5b943a33242d94a598042006434e86d1013a2866047891680e301c450c49478042006448b867b011e251a43ec87d1a7502163f4876880cb28ec2408479091602140ea8a590bfa0194529891694b328ec04281d5090211e424585fd1431295e4a38916810b11e42458073091611e4040806b14a6245a039c071010a0782035c06b00e607824d9c641136529563da8b4c94a7008400c867b011e02a250cc08500d22862032c07300ca28660f086b914312946010801f003219ec4484a4f8042007c08a4a3b922e11e42458021003219ec3384a3591b620d211fca1b194608fc2384a3398b228cc62d42e998b63164174891888d72c6459687b508d50bb648c8c4510ce319463c8c8b193e32d466485b3143a347c513846f113621b44358c5918b60ba4176892a94670bb448c4a2f913611ba513cd1b13c9286634e86d1040d18ae38e862a93f7344468c49b587ee04f44bd406d83ba01b40f149a7970a2e6a360c5390d81254654a8a268faf1f844d387d691231374448467b841e19ea493c211122d0f961f2811f07d5126e49084cd037a126a482cd89099e361a459c7590eba0b2a444c2cb0aa2168c34c46f18216043420b84dc8c271684309468b888226d2313c7e90e9e27f431382ca8c271d6c40287b88a1b23bc286455b87021d6c3dc452b8e9e27ea293c2430a5112265c8868b172511662848a3487ff02ac05682c887bb286c68e43cb8d62222441a43258c4e1f6438e8550854f021c35542a5828625ea14ec56705a1047622c83e4817b11641f54039807204ac05e41138b4a168c16540bd916a22c445988ab063613cc27484ef08f61224241848f017a044c2d18a4c8227048c356831b05960a6c08986c3023a1b441e587c702920802089c69b0c0a14aa05ec6710bfa1c1c05e85a30f721f7c4828087011226f43c8880e817b0a9c2d385a5017a1424165890f053a056c0ee89270fd208dc36883cb0fc2245c41c8381042610842148a1907aa0f7448c811305490a9e18d87df120a021c04487e913fa1b6a0adc0870112242a07dc0f912a603ea0a4c0930f39048e2d28148823b1ab4522831b0fbe1b0c2d385a5122e1b44165890f053a1f8450a838108420f541fb83f107fe0a9448c40998f221e2a01cc483063600e451785a50b460b2c24480bd1232123c091815b023a026450a891682b70c6c01c8a2f0b4a168c16580bd0e361b92091c31b0596246404a811d0e361b9208ec11d08ad02f62d2831b0b460b2c3764039825602f401c815b0636149c23d84890906123c29580990852181452682a702461542153c69b14961bf43f489fe8247047438d86f0817b00e4279815b08f61224247812b0636149c52687e90c4e154451984210c0a0f3c34d86fb13fe292a01cc31b09e6056c293803909d213bc23d848f115e184c05e83810f7102f637e831b0a4e02f4469812b010e292c3ef40bd91a604ac33888c711961a7c36887df0bfa1d0436786c9120a245c0448123042608343f487dd0dee2464153892d064a28a449585ab071a02f407f86270126156c1654613891e11ec24488cf02560f3c210852a8b57050417382ce861f24d4309415b89e61d3c4fe4149836606bc4a8409780a616aa01cc4f30072056c04b85510e9e27f204bc12b02b600e427980970e9e0c6c23d84890906123c3dc89fd05961a7c3688149061e0264302869b149a080451d8a4a8293245c3ef8a4d0246292c16780890292055435583d09477024c2ad430f923220e452689170ce207c4084830e932f01242db49518d5a24d434d45f78cce234c461452b942a245a0adc71b007213cc3a787e90fb100e601c85a50b46142418d82cb0e9e1c0c4a841238246083c33841578092040201cc997012e13a4277847b0912120c24780390842055c0a1891682af0fac1db88388073169418d85a3059600e4487815b0286245a01cc5a10b2e169c3a785f7011200e433388d30796165c2d385a1007204ac2d2831b0b460b2c1e786fd0d861b4448b87b1040214ac0ab45f78b4a0c6c2d182cb0e9e1ec42fb492794961a842fe415b8de61d3c3d8811d124e1f2437241578f12024c3e387a4807304ac1ea81dd02aa060c1d783f707e208dc26e892b02ae056c4fc80390b6e245a4cbc91908ad17de3f485f692a31c6c4cb494f82560772493c6f3119e1e2204bc09708591c1638186e4885b115c48c433791a2230a04bc337010e13cc27484ef08f61224241848f012e10b438249058d5a04ac5254705825620e41e54611903a0cba08ec7030239) (ReplayFast.packedGroup 6 0xf6e4678a36864712340798265923e25fc4b485f080e30bdc48f847f01ae1aac03881330d8901c617b8017002213ec35587e9123e121c23f8495091a1d7c06d80f3020a000448c85fd0e1e0f6c23f82f7002e004427d86ab01ae041409a83cf088a0f44000875f0bfa24643f4891f0982041423f80d705ee005c00884fb0d5604d41e8800101e6036c3af8495090e059c2fe87e9123e175c2e9826b05b202fc132838100e218fc32086430d7e13e2038c323122e000c2d48071075d0c8e17b875f0fd20b043558167123e11fc168831f0df1099635581350bae0b643f485d3058209ac0e181b10fba1f842c0863f0c82190c30789b309f2139445388c711961e1c132871f06461b3c318458187a2062405f83cf087a110422285fd123216a42728787122e1c9410686170d1e18ec31c805508c60b4c1bb85c88983044c3dc852b08fa189c40187ff101e1e443c2878711a6231c465871f0e4a160453d86170d5224b435e883f07f10f6e391873308ee22ac3c087850982115c4bf87ad0f5e26cc1f6844507b60edc1fc861b0e4a1c9c12186ad0d521adc3f0806d0a020e0435e883e8e471fa438785fd02261ee42958627101e1e443c28787118e232c392872314f61862387c3250cda044a37cc91901b603cc35e863700aa0b4c22b46bd9232035c06d80f308c60b4c02486bc8d7f231c46585008b930dfc49545a9879e11141e885fd000614dc30b8a730d1e020431d8639059e015423181530435165630e85839336186a1edc91f0c3211144bf433b82a62512160c1ed03fa25620eac5390fd2247c04485610ad6159c4b581d512d61fa446786f911161bec51d833b0e1e17220eac1d5114e22ac46388cb115e1dcc2ca8733026a0f3c539844514f6160c4d941d58ad6022429c87e9150615ac04485390fd21eb43d58a3b14e604d419d83db0c3a0b0435f85a90a020752541c7890dea28ec53981350676187439185a90a55160e2c187a68e6711dc39985d08b2b0b2c2ca862694e70f3c0ee844514e529f635486b7125928ee31e8641147626ca53dc63f0c86140249ec667127929e604080e894ef278c22b809f07d929d622b83ee94e7090c30b429d853a13e2528c08114a11be63d586f88e67051c4f14581922e121c23f849500e302040388a5082cf245c246810501e6036c00b801109f6000424a847f090e059c2c0411d828a04722c0c919123e014c230855b05a5059e399891f022616942a8891914aa014c23088ef1046160416987c302ce0dfc1bb84410c0229c416c85d1028e0812538c213041a24aa537c08f14bd29b612186a094d7245c107813d0409251648c82dd128a086a353c6a70d921a82534cc590d66316a52ac4670a3525be1bd804f0062032c07e48ad977a090c5dd4351915a0d442c98b3486a30d445a64593967e2d044b78b2c8a5f164c2974a53921e262251dc56709f128b60ee80c303bd28761728918874f06e41d38a149437021c11d81dd12e325c40ed4a098fd21cda1adc35b06c60d7449549df851209c228dc4cd0a35277638e852c92ff0e8c4bf459d82da1d2219fc3ff067d14ce29989208b3316642ce82ca93b72464029837b05a501ce3ce89c50f3d01ae035807300c602a24ebcb490f6926ae37680eb0dc925de52d895d8eea32d24a1c63d0bbe186a3c1c29105a51be637c878291ef139416887010f4d22864508b7d171123d63f4874f0fc5231626188cf093522ee058869a8e7f316439f8c5a913727741838031059614ec4ed47fd8ffa226a363c6c7113510fe36388f48823104421f43b987722d32456c351169d226e50d88f68e57286c68f45b38b6632c4665446d88de26541c189e90e551146228899508da310a44cc451187d22462288c3c8b6716cc50e4471999e11c20c3c53b030d216e2698916833f00540cf480d804222423fbc10907fe03923e3c1cb12ed0bc615782f113ad1f0e3a785f68d47133451645ff8d9a1a8a2cfc5ff0b3d1d2605689de8d730e4c4eb46118cca158c48845e79242233c40b88ba8a071334281433f801a0cfa1cfc2b1073d166e3ae859a8b4f1d9c308438981120e222b8c87b101913d604780fe89b323bc41644d591a6204a23cc3a5074e0b2223ac667102111ae4d98a0c875b0eb413843a1919e24821cfc3a513a90c9e66684708533136416582990f4d0bb63a485790a21067e0cf89d4858f1d1c490429f8bce263a12bc39f07420b2211fc37b06b507563f6847480cb122c240894700c9063e07f89430201019661887f71412122c5aa8b67113e2cb41dc8a3b04ae257452a8b6116e622b43da8b1906ae2cd45a48b5f16de2e2c3b188b71172063c0e7898300ca26ac55483810eea293c010801f0ebe31c4660848d1aea120423c891f09de2e9c2cb85a717662a5453f841d046e13742ea84ad08a221945cd8c3d0e722ebc208843f1872314c39488bd18d231ec46282ed18621fdc5b3848b16aa2cb41dc8a3b04ae257452a8b6116e61ed458c8357166a2d245af8b6f17161d8c48f8ba7176610742288c3d1412293c03289830b4e29fc4d58aa90b2e2a542568b9b175e104421f8c3918a6175443287390e5231a444f88ad116e22e445e875f18e231ec4628237026a17f435c85a309de04ac0c781cf03aa1f1c3e687750902361c660848d1aea352414f899b1116221c447861d1a22)))) (q (q (ReplayFast.packedGroup 6 0x3194549495f8da21a82326c3dd0c9913fe61c8ad089530f5c4af83d08897112c2548363048a13fa56bca2901f9262e19084c08e1b262c35f45c79a7234ec2e3841508261c32341c24f01f1041608289168d031a04341878495ab1cac698498b957221921e6c3d313160f32569cd3108e20f72568cc4d15812b3e0588698959b12dc1f983d09597245c10a8b9a95930fdc378845e958f2ecc20e496b826625aa562cb49151d2b0e53881e09583318c5494abf838207141644abd87020d3c3f04aa5954a34ea55dc5f916e12ae62fc885e8f67316462d873f0e7624b22c5c7b30b152ade61d8c4c956b217c4cc4ab398c62a4c6454ab198b20b9462d49e793ce2a4a329c8cf0ca52abe64f8a5c955b2ebc2084aab8bf22dc45c2407980f220da553c721112d188e31186be954b104c20a82ce88bf27e401b845f14252a8e37d88cf04d1075669c81d51a752a8631e85df0c31277612680fc91bf28a42e241958b6e03ec0ca8a2891b314f44ee461191be236449645798af2184254fc6cd0e8226e434e4a9d986218c254dc36309fd2a66433886a952f1bb438245bf83ce13942bb85be88eb2484469847494ff13742db42239722088c5c948318d9e20c238ac7150eea28ba472c8e5105929d61c382d10a7e09f2380c7010be529ce40387268ff72cb45108a728acf13942b386948ad715ac3fd43db8e8e0f6a539c5f90f69279e6228c3b189a279a405c80b1061194e37d87808c97192c32982d0874f049c1d34a2789a61334416422f972208bc5c949e9900a1f8a0b1c13d02c51c660998718939f131c4e74839806620e24cac87510ee24b2439c8730b1522b649084a5098e1b6244ec4a5095224aa38cc4c3119e0f3a02bc05500ad11be53f8a2688db29d444e8a7308d90e0e53a889d14e622b42378995070627a438c8cc493cb29fc4f249ef94fe29d44f74a0394e62274501464d94fe1932435ca7510d5108e539889d115a108a2edc89d14e6176a464ca75119116d653a85b488172274205471394ea227453988ad0e251a3e44e8a730d1d218644e8a7310c1175644e8a730ba91c5653a8a73113a22b438a4a21913a2882311c89d14e6188a50fc89d14e6287a2e5c89d14e6172a07ac89d01e917e653985f8913f29cc44f400b94e6002c5b18b78910b29d4539889d115a22122a9ca7f0aa5162e53f858a952729d463c4a9194e62d82547ca7316bd2a3653a8c7a951701542db4975898612c440847fb8ff6255241cc0410061128649084a112ea1262094c12910712a2609984b1079d0446125811109e904de09b883882c30f4c0b08179879e05e41e9463194e629d444e8c450c61225e53f8879112d21fe10a8b7a83ab075418f887e845708ac495486390c61042543c92111a211d2191c12b06452a1637d87a2950724843a784d4950304cc1914a7f9b0e216c6c44a7598de1d7c638423397161d8a04bc0971231088e1118916845f08cc11782ce94e72d540df8b568d1b245c5be8b890d1906fe0df891692c70f5c4b183d2947719ec3cc4a378d9a27d24ebc3dd1a61266e27e8788926f05b449b499990ca1afa10fcb91043e2e4a4c3cb67042a2dbc4d3496b8962078a4a8c133116d24161cb84b108d122de11d89f6884f2274554810f084d1e7e3d089cb0f3d22ae16588b30dc9048609581208837227420d8950913b29fc0588a8090d32dc45c281048eff2244628457d8ff615ac3bf4469888626621c5c38b071211a42be48078cc6199416545c18262077a20dc41b01ea170455447a38fd21e222cfc71d0b3d1d960b8817309f51ce60b6816b09f51cce167827b0a41160608485808e4f1abc3ef47238cce1f7a37cc41117362eba36bc129079d0e560a18394882322b4208446d915a11b235fc8ad0e711076456841c8d7b22b445b4347915a0d1a347c8ad10d118c645686d68ba712fc09983cd130e0f3a2e4c8d30f0116a62c787f30fc512ae25584fe8b0300dc4844519923e0e3c256c443086912560a283ee83ef07dc0f8879888a70acc230842e8833314c4f9440592421d3c28c440392420f663ad882e873b04c41fb83d4864712fc0ee41d5880610141674167873a247a082c215173503ce3d782630f4501c648c80710112005c00884fb0fd2247c24a848708fe12343af80db01e60414000870f0bfa25fc22b89450b0203cc48c891f091a000408280d7002e004427d82f7192e1d7c24a847f090e35240b38b2d00e20c8c58c80db03aa2a545aa8613100e2aa407a887b06a22d8459a89d716be2dd4087876516e22e2c3b187b5095a25fc22b84450bfa1fa43878089120a3204660845307b2136c2eb86ad044e0d642e143d9915a30c440380f510f60d445aa8b61113a2cb459a89d716be2dd445088b711721ed458c810f188a2464638877516ce077c2ea8b9d174e245c5be8a6b176a2ebc10a821107b2107420884c11876224445f8c530b6a233445687b5163231146188b2d18e21dd45d3891716fa2ebc10a86d710d20f64208886d18761ca44f98a2f18ca31ec2ab8c79191e322c6518c9f197232d41938a5b0d8e1cac68d88fb1a6626c439084b30aa610642c587b30e2234f469688fd1a4e0f6c68845818226189c23e856305a6012433a81e1122e115c10682130cf6054c1708a7503d620243454453826a114c1db83ec8983316462d80bb1385) (q (ReplayFast.packedGroup 6 0x4d41ea43f187e20fcc5a740d78d5a292a030c06109e61d0c59e805308c22ccc26280d706161204245827f05020c0417f80ab00be295a118cab513dd08b6118822d059d13162588397035a13140de8916898b148c2668916838b19641b540618e862cf41cb84b100a606b42308b5101ae0c2c03080d716990186599827f05020c0417f81c500c2017c36c84c5072e11841bf83770872110421e8b4f115a245a262c0fb02020954126810d098a1a2c3e34b51872e12c40d684a1122d2d3e514892b049a297a52bc91714ae1714084867a969b0e8c17e89f6871b04341c64b4b9a921c8232dc65b0c2d21f643e8d38807714ec01d4b0f838a01d2239c08101cd0dc6071847309ba2c3c396428586da0a141b8429785020a5a440c2c318b22202035c08100d52cf61cb8b3c96930a441694b3d967a13cc15981ad08c2245c2e68765096212825a3c88b138f271c3a880eb0c560cca59ec74316792d160e081c50f7d2d0e12186b501bd2cf640285a10f712cee48b84cd028a080224ac4cd092926be48b84cd135d2ce635688070d352cde0de891695cb04640a086ba934f2dbc4d38aac95c715c43da8ac4835b0e5c2fe81ac95af1424382498f8fd218ac55e45058a0a2b923dec1310ce202fc1ea45138122297a282c11902820b7a0d6c1ad0fd2263c05887bd00a61d3c2308917049e141415c80d1056e1f841c080fb01fa20e404884dd02622492282c4610f7a245c4c78b330162144c2668917049e06f44d1850501ae137452f809113ed29be0838a6e931f144c3de81ad148e263a446c88d0871263e3a7808500a611843f483250ab6173421c869b02e205d459982d3048603344fb83ff038a01ec07e84dd0786028a289c51315ad20e608c814105a904ee09d83f712f50d6e107835a8a2712343de81ad091e245c5778483128e00e43df8053049e14142d180b10e9e11843f48b3309ba0b3c07e85c500060e0455e80930c56144c57181731071144e3f485a30b4a1d3c28488ef0a26144438784e50bd317a44c74b33823205044a24ad78f7a2b5a571ca5515de03341644ad7835a291c2478483122e251c28280390e9e021423080530e9e1ee42ad880d05a6050406682cf07fe265a4fbc46114160dd42e6487590ea34e23dec1ad0c2516ae0b9817105921ef4571437582e20b221adc1310ce106b648b84f3056611841cb81ad0eca17320d6c4b1072e06f427982b308c2268c4e784cb0872110421e8ad708c20acc21c83c7087a173430281711666168440281ad06ea23d41ad871b0e3a252c2a880cd02ea19d416e867113ee16aa56bc24f06f602bc0298ad68b57083c2d54b338b9a10e43028441087a0f1c53886711353199c35689a89663204c4e98810965f041c27a49a98d3626a435046af8d5e2cae2cb869a96532e6c20e446388c6247a4e2ca95084d15f64e2857c964f319c4644b258df62a22397c6fb0e5d2a6e1cb895694cf130418f8a688ca30d744b94229898208a453342b589ca19441b542af855e0ad225dc6b10d41109625d8a9a87bf10941ef4b2388b2168c3ee4b2191de1f0c3ec88231042044a58fc1bf0cce125a1cac1c707292c765be8410963732d42384b17815e08fa568c6cd15a12c5644c8c509317262c5344afb8fd22bea589c1c90cf912ae12284aa8ad31ebc2b44989927626222d8c5b111e12c46494832f05952c3e19086b2874f05ac1d34af7987630c457b4b0d8b4a168c089892916171bcc3824b098986233c24c4b078cce1abc47846498ac21e02323c6470c9224b22ffc6af0bfd2c1607a873c9607319c4bf4b01896a021c0f04aff933232044f74afd9a3634b46a18721096610941ef858b0e22155c69e4afb87b61c3c38d8703089525de6188af689ff30c426084fe8f3721bc4bb40e181ce038448480890f352b2e5b38b6f10962b2a57ccca5197122064408ac095ef1ca45498c4510cd2b7618d811289370e44258849a954f0c8426e4a9196ce17544cc887f143d202e51785b310152a363f487a3134326843c341ab83560982271c021011e027211ac917049e138a115cb91172608d411549ab967e192c5a0496f8e5634c42ab8d4112062a9a15ac2fb13a902d605a82b512dd0cfe0098015067d1af638d81d11355114635e8450868f0d1c22848b98d7a22e22a9c347117110962a9842491932a344644a8f951a32424bfca8d191d0ee61dc8a9086a30d44548441d976a107249ecb4b151d116e222845a8583080c160480d92320e0402982d68f8f25fc48f45fb8b4224f2229c453123d067e008819e8ab70dec2ad44eb803e2032225c1b30f8d0e4e275844a853f17ec14f4187826a061a178c39305e10a561488294876304d41d8486995ba245a432c869122d1afe43286be95eb103420784dc93bb28a44ee892a95e728a450749978212265a578c1c500f60772296c53d0a592bbe03d867c95db01ec5254995932a34ea575ccb9192e328a574cc3115312b9e143827095cb137407e4ae3812203e203fc07f027d01e60458078943f287c35f4aa598a2319a479caa51a7121d643a8d3a841308040338208906323cc4184ae18da21a6256fcb9b10c52b765be886895b7325c64f480b8e5611ba2edc55107b510462ed841084af12c412b84988dab1b544054ad98bf2212a2dfc1fb0b7d2196430821510c92b462a086329527) (ReplayFast.packedGroup 6 0x124e0de89168177146c05d869b046a1d0c2d186a10da222ec0298461092626bc4c7862f0b9d124e40583970962148c249480b837a245a05dc51b046a2e9c55480f502d22c6457186b5152a043c5018acb155a13cc5b3887b06a22dcc5b78b8b0ec62b1c44c8c4518a227cc44f88a108a222f44648775192e23346ba8a551a9205c40b98cc1096230c461c8c4d16c212042428c8112fe328c65c83270d8e245c5be8947042a217c05d89991916219c1ad84c1193e21ac65a880a96c3295425883970a46245c2664b5f82e2014c230869f08fa1b445af82d2901721b44054b5f935e2cee06d83fe94ab06f448b451b89620e5c230851b0e9e2cec3a788cf09620e5c230824316c2233c46184cf09620e5c2308b5f094601c41858af107b60f0452a4b6188760f2437d815b16be077259dc42f119e230c26786a116be1b4425180710616135c59d4b5f837a245a584c397122e15d24d7c0f905a6017c06d830a8a370e5c48b8574806302b40184235846a13cc5a44235846a118428d874711862d2459b84b1072e10bc0b9817107c2134c48b451b89620e5c2308b3709321d0c2178765134108d611a84f3169108d61cb8461166e2c245a48765085d06a648b824f00a61184281851b135e051459d828d0516019c05f823506160b3c0d4819a861f06fc1874b5d8aa220425adc5b511992d6648b81bd098e084c1034b57912629f208ec917124204742708a27102619bc48745438cf60b9c53841a7922e093c0de805308c2146c146828b028a08d44d7830b0cf6066c2a181a70a4a0ddc538419d82d206740cd4b558b3a0b225a4c743134107e635b81f896171ab42f0861a95630a2c26e40bb95822bdc55880bb045e2662576c74311ae1eb45424ab589960dfc4044a6390322c2a52ac503122d282e15c87e90fc1036657180d90835276e1218a0a924b190430c48f591a6170a46fc4c907d5187653e861c835b1eb40d6488189960de2426c29113b51dce3b987a08e03139438082d08ff30a2c167458d8b1a2a52067c6ed14aa1b92030c38f00c2033c15c82b312421d3c3f487e1108e0e0448b865b80a6093c1e380fb01221efa202c9210cce101206cc60d1529035606c80d48b372484333859191a62cc2035c67b00d60b3a282c8ef0dcd0f1e0dc81208153020405440d581aa076a1e1c2c90dba04821dac3f30bb2213442143718d6a0dc2067c5fd019d0dc62c8869a85db168453141f98ff20bb2067c0cf071d06362d08805031906b63d484e50a6e196a0c6c62b11e9033e0d6891700c224843a386fd08c22d54029824f03f223bc3f480cf049e014c3a3846106f603ec55a82d3012616ac14882810f421ebc5a440cf9666237c07d8ab505a6025c049809106160a440c68281086a1e841e387af124a02b401885b7019e032c062837083f32d5402981ad122e0184490874708c2166c0a281f90d5a199c46988bb10261a8c270813b12f6033426e83b5110217120fcc0610a0a093c0298c3108c20f0c03089210e8e14143f48775192e118426188cf1a2235242568b1903f22e9c41a43c3895a2c641e18d4912421d1c3f48775192e156c55e85a50b461c6c4c785511022207c6888ba710690f0e07d8ab503f202441e18aec91bf1fa4490855b157a16942d1871b0a12154437344d59242199c26a488191be10d20fcc4610b36093c02980fb156a025c048808f0616150c167813b03f20d6a41acaa901ea21ec1a88b6716e62b8c5b78b8b0ec62b1c448800b1142154c6228c51117a33042ab8d27021e093c6b989210702156c2b680b1152a29bc5018acb155a30e44f98c4d1192233412c88f9120e0f7c43987211a8234c41ee83271972328c547888115820a141fb84c08a0b0514127805308c213b427880af06f616dc2828ab5021a20d409d4b5580c224842d0880511ea1c7438d85510e0d2bb61858434852f0a5c13f4a0b92e2292a46fc091061520d626485ab13ba06940cd450d92421d1c286459b829e046414242ed919620d20d6c91700c20bb41c787e900c224843a386fd08c213141998439076a10f4220859b11de237c02987e91042208c2848113062a11f40d648df880619b433785510c561c122cdc4610b9a05c40298285028a033405e89f707fe1324268809111bd0cce38e833285db24842d0880511ea1c7438d8551071e11842e68439141605d434d83b5078e0f0c2cd880512421d1c066874d050a1b9c17688128b3727dc36e8aec85db14242cd877305d92d4e4958a71046e0782128c4d104a20de25a8c0a503b50a160a283e8831b06341424b4d8da229b2142c31902ba0a1413f4b4980a61bf43f48b49015e291c07c850501260c843cf80730f9e08f25a2c95f01f12cf635a858d0d3915a63a18568956b03341694a578aae34f252ac70505222952256c1690959268640285a10f71196638d8806867b349c2ab833c898b111421c43758b8613944d0430b82e60dd2140c445086906b623089f7019a0b4a030c0610e8606b40588084835b2cf4230805300c20acc3a182b90fd21f841c08839168a03442588397035a0a0403084c5168a0adc068848106162bbc48b430b872e0b2409089168503148c185827f05020c0417f805f14ad131603082b305721d0c3f487e107022d142588397167a014c0d68499122e048412787bf00be03e21f9c5d10b9e))) (q (ReplayFast.packedGroup 6 0x2c4508553188a314445e8aad1872106446488cd04b20c6c1bf83770456121464089ef13322df442f40f18ef60f42052cc31155203d443d835116ce2dcc58c8ae316de2e2c3b1810f14062b2c20e8891155a0dfc1bb822b01621dd464b84b1169e02941e8813101e2320418284e70426245a078cd11155203d443d835100162dcc4508553188a314445e8c3908322324466825900a627bc4cc885f16f61714558849480cf0e5c03c818908c210d421e806700a6035404b80f109d213bc2588061031e04ac1ff819e831f245c0de85430ce1062603080bb0b9e014c033846101aa03de413824f122d02a607d818f049a043408484dd02620f3c1e880a90d1503c62308079085d03561e0809680cf1fa42308079072e0a042e78aa901ea21ec1a8800b16ce2dcc4508ba709622034660810f00a602ec688806107020ddc1bf8c970eea1d0c23e87e1188a02c42cb85a31a9212b421784350e3618ac54a8b1909d210f4618893514062b8c115855316e22b2c5c58763083a2ab44488c3918a2106445e88c9119a0964078809301ee062402280310a76019c1e881350c32035414887a50f5e1eac4d940d58fd2173c23e8461072e20341c08743095a01e40298061086a168c3f0862b017633045d385971a9210bc274843d186203c407b81890062325c3ba80b115522c640878a9514060dfc1bb822b01ea2b8c5658aad188a21ec1a88b6716e62dc45c58763083a22446288d111872106400588a10aa622f446488cd04b2011403389170929019e2588cc100a60edc0cb8b6701021b8c537806900ce123c5bd80d51aea217c1968afe832f027c1678153023e28e204fc0a7013e066a0c4c18306360b2455f8aef122d060e138828c81e30dfc1bb80b1169e2d6412789168153103c0c48183081a137405482ce80f303c403c85cf02e61814258805308c21fa45af809705a602c406d811b135e0c2c55f86d100f6017c350818f04862922078c5cf06fe0ddc1c0817102e601e42428c81155203d443d835116ce2dcc0b48b1915c62dbc5c58763021e248c54a8a03159610745d38aad1132002c450845100c20e5c3a18775192e12c44068cc10176344423087b9188a35240588c51117a27cc464897f119a328c12c8cb9064e0f7407884e90842123424589631aea1ef44f789e51a32296c65a8c9f1916065c07b805f0616036c4a2816f0456266442f8b7b14de13fa0cbc37f06ee0fc2078c0bb1a22203466083970b9e05cc0b88775192e2e9c55480f502d22c64571810f12462a545018acb155a21ec1a88b6716e62dbc5c58763083a22646228c5113e6002c4508451117a232446682591a920dfc1bb8079090a32042308439087a110411580f100be0c2c0388d7516fa08c2078c3970b9e20343a18461070210e4220837f06ee10f43dc80b1169e065c5ac40a5876e0624338407980f20e5c03080bb04c210844b185cf02e202941ff819e814b025c0a98053032e209a03cc5cf06ee0e041cb8061096202ec1308421079e258c05284e909de248c3a1880d0f7202c41478381072e12c404981a701e202c41bb8061072e11841488079046e25ca03cc94504e2054c185807900f60b3c02880e6834f01cc2678917034e06f42878522851f065c52f8825080e1372130c3970e861814258880d00a61184147809705a6046c41580b112a619d434f87b90ee21b4421c8917037a023c4d189cf06b60b3c26581f500ba0b9c130868a9057173c030828f012e014c23082d3023602ec0cb882680f305c40b9830b157e0ffc03c482789620e5c07e84dd02620f4405f8671037a245a147c0bb00c20e5c2e787e9096211841c0837706fe11f40588439087a11040cb88250126245c0d381bd09422bbc287828f061520962588397161e297c5a7830b04e20a1c26e8131081e0f42406c46109e610bc1cb84f30eca12c448b81bd1381202e2db89cf099628a22e7cb4908c2146c27984b1072e2cdc48b89c08a3713cc3b2842e8927014c4af80fc87930b5c1e0c11b05a508d6426850e82ef0a2c1f740bb8bfa118405d86ad0d4217841cb888b095a18a430d40bb846a05dc05d882b104a0e5c23083c109d213bc4148827104a12c41cb84610926206c21a83c9138e056c4ed891689270e5c0d343c18d4212b4314861a846b05dc27980bb00c208d4246881d103e044c0cf830b062a189a11ac23502d202ec41588250a360e5c3a188271052056c3f480530962090c24983970e86209c414815b096211842d185a5101624a452583c10a06245a249c69f08fa2d7c36880fb122e06f424987988a371a84314861a892707d4291423582ee13cc5a4417788c210bc02980bb1052209c258839708c205cc3a1815b1612207440f843902260f2434d855b14960b4c1468abe8177146c27784e901760e5c4a340bb8a3613cc3f480bb09d213bc11a805309620e5c230874302ee122c249805308c202c421a843d079219c448b82130b9e29c2249c7b908fa10d440682d3087a0f2408d86710a86245a0bbc51b09e61fa405d84e909de014c258839708c21d0c2498b2b09620e5c11a851b0176124c29184e909de014c23080b1086a10f41e4867102ee28a448b81f50b892cae3dc847d086a2034169843d0792046c3388543122d295635a8b2a9247165c491494787b6069a317c29105a5173e51483770b6d) (q (ReplayFast.packedGroup 6 0x143405780fd021a018407880b508c200244908079148e0dec02980fb0126018c11a874711de21343d087af015e03c404b83210d6613943e78730816b04c448b8091041e03540b3839907361b9c41685ab016a06fc26181e281ab04c405780a112c605e421c840909e22772031c0af071e018c48b40cf8c5616a2052c35b00d501e6004892100f219bc336818c80f301e4366869e814311042768241084901e603c838e813f04cc0a840798162002449084610b42014c1bd8917049e03e40498063109a1f44287406789860d6a031c37b00a6093c51885b708c209440a28063051a16ac02e843680c70a1416f805b075d017621e8441132e28a41d788de80a3243c408403f92421424282400988c200240df8063007e014c02e8667122e093c06a86650cc61ab41cb8061050215bc03c87530c561fa43ec87e101621a5c2d281130702200c53786ed019e0144078829b064204e404f819d0a0606b45888a8d095e019a03cc917049e19943318053072e1184052862b0e861fa403c8917037e0e5c27980af06f62c5c4a68b1f06c6202a03cc7d90fc202c41c085b701e2042c0868139013e066c28181a501422c3403c40d5872e13cc057837b129a10ec45685b7088222045144079913a0f4202ec03f122e00240df84b106b60e5c1e3824f00a611843f4805d01aa017401f89170e86036c2308063072e0a043f48c97001206fc258835b078e093c5d380530162168c34b869101e20e043f084ad0c5601e41368c810c2a121429d803081ab11f41698b3b01e1017601f89170e86036c3f48009037e12c41ad824f00a6018c1cb846100ba0e5c230800900c600fc06d8917085e13bc3a184e9192e06fc258835b049e2e9c02980b10b4612b421a843d01e20ddc4c780790cda32042918087098e2d4a02ec47d064a03ec06a82d70a46023c0ff82cf00ba066a078c0fd01aa1372077c12b0ce1036e03184f308a502a617789c2807f02a401f40bb8fd218ac42340a988c2146c5a4403f807e0022052c91709de132c58f4063801211843f480630ea61d945a48053014a198c33289170c56093c3ec87e101620e044d740a580c61d940b881731692014c2428c81192e1d4c5d3816900121184258807905a6036c1ff89af049e245a03ccb1906ae0d445a48aa901ea2b8c5ba8b6716de2e2c3b1800b11422b1c228810f188a1dd466087e9037e0e0423e87e10162165c6a4871b152a1c3c48b8b7d140635d4127821506b6261c42f8a6f155a2664260889918762bdc45f8419151e322c2da88d51946327c65c8cb5064e296c363872b08de28bc574886c80c700240308397037e245c577830b0305017e0498a5e807f00fc5a440458e8627a201fc4b1037e0e5c27984990cda19bc0c64009808a1ab400480b10fbd00262fe803f008a1ab42e7805301760e5c030846100be118401f839705021fa40048753008a1ab4406805307021ee43f085a3095a1c6c315889b0636175c24282270c2a0d64392837480bf2d1424980ef00a2137403384c3095e01e2028c05308c2035201fc4b100a201140ba85a30fd200243a9880d08c2173c30286ad0d421b4402989af07021f8431585d706fe248c05d839700c200fc02f86ad0149017e21c83d709d2018a01fc4610da2014c4d7837702e605c42428a5f00be0c2c06d803f0435018e203840d14510146022800908c2173c30286ad0d421b4402989af06fe02ec1cb806100c601140ba85a30fd200243a9880d08c2173c30286ad0d421b44029817302e226bc1c087e10c56175c1bb8485124602ec0308a5f00be0c2c06d821b007f05a40b9839708c2029421c83cf09d207640eb80e301ce0db429d8051007e0dca052c1690c0a1114314861a80f30e5c14087e90d5a1d0c06a84dd0642027c2e185370c82185c221812f0799019e04f83d10142026c0cd4009808a1ab400480b10fbd002603383970176173c258807901260024029806108c2035405280ef09ba04c404f83d0814b019c2e7805301fa093c48b40638216043403184dc801312c4022856f0d5a173c02980bb072e018423081690c0a1a8424986d1021604343a182d301aa0a4426e83210262018c1e7800909de202422284cf035a1e8203cc05300c2118407d825501aa02a2033c5cf008a1fa4356880d00a602ec1cb806108c20e041bb837f0e8611f43f080b10b4612b438d862b126a0c6c2eb86a10da2019c049818300f201841cb818302e60c2c55f8aef122d01e6140861b044e0d6444d84e5157e14440d440678962014c1cb8461161e040c085806309ba2b9c18582c90502226a031c131079e0f44207868a808b0114033807900a60e5c230806305a610bc06d848b07fe048448b4063808a173c02980bb00c2118406a80f6808b173c033837f06ee0e043a98079174e12c44068cc100a602ec1cb806108c20a043f487b90fc23524256842f086a02c42cb85a30e3613a42468481091610f454a89351aea02940498189008a00c429d8063051600144a2815307a20fb409a85110c321ebc4d9406380c6090c11b86150d1608b416c406380c60b3c09880f08313019c23083970176173c4068cc1174e01e43a983810f7235242568435085e13a421e8597152a168c4c7848d1aea34443ba8c9718622aa407a887b06a22d9c5b98b1915c62dbc5c58763021e280c565841d1122) (ReplayFast.packedGroup 6 0x1a2c0b4891882bf137407380330cf6245a03ac31914c901b613b8017002a12344c689190f7e2752023c07508f6123c04f807502be24144c684431512053c036847b091e1ef404082cf00f624dc0368019007208d402382b71231011e0198133088608ec0c98047006108d603d82c8845722bc383421985c229c20d2c0890145057e03a806d091a11ec24781a500ea01b423d848f010e057c48c80e1067e024448b41a58d5602240af8919122e0694070407580ea24620abc083142502663ad8a4081170d9c4b94075931a13cc03a875b160e1bf4036848d0906123c469809908ae055c058808b00da01d437e848d0432234c3ad89171626022403e890a843303840a1891681170fac10c808b075e08ac18c890b01122c4c48b422b806e02c448a4219926e04a4070415789e6123c241806d00ea2634246875b010a184c04c84570ab62ccc22b8519126e02ac0458917132e26d4167409991a61d6c37e88ef0f86208c41081130fd2189c3dc834d0ac60262070c7bf16a901d63f4875b00ea13cc3ee880501c201d40ab806d07fe0c6c46884f30fba1f64333871d0c5624c437d8563046a1e2a070cb07123201d43b4859d02ae199c036848d131a038422b822b0d32245c3688a6f0072069416440e18cce1f7c12184f30ed216743ec806d091a1c6c10c896900da123c4c6893b062a0b2401c810701c2061450a891684331a6448b86d1034a29bc10c422b8c1610d20abc98d123201d43b4847b08861b5c036848d091e055c036898d08f6110c36b89190b3a0b24048891682af16741ff82c900f620da045c08b130101d648c806d08f626340ab859d00ea0b24115891902ae1674036807505920c6c08985a30b4a199c11884f30c56112c3cb87e08457110c36b40758162123424784d700e9055e27985a101622464246847b091e263415c841f0fc22af40ab8919056e01b412682c90072023c48b415782ae168c2d286670636044c36b844b0f2e08c20abc7bf067e20dc4c0808911a624bc115810902ad093604889168463234448788c28457110c290421980720b220b7c55b05a505a6227843482bb00dc06e414d8b2e02c4500414b8d921b3c1b540d186d6266a036c4f304560344066847b0906123c27484ef131a246403684f3000208ac06880cd0dfa11ec247898d04ee09d43a78afb08861fa4387814b0e9e2bec22189190702053447787e90e9e17dc59085c910461f34118414d813e1ef404082cf0092115c169414b8f7216940898b231046234c04f87bd0112020437b82cf0f5e000c4ac829e80db278c53b845714720fb4036891908ae03440a581690a31052e068891908ae2ccc2cb84dd016205bc3f4874f0dfa005c13b83bd049a2a342e487b10112284c0ae836d12e60dcc11c814d142e052c10c82ce849b19c42a1891680db033448c845707da03443a78b3314ee00043f4870f0ab60b4c02482cf0fbe090c3f486fd0e9e09dc1de806d0d0a172210cc21909d508d6467878f0f221ddc461880f121d08c62b18626845b17b44c4412d847619ec035812d0ce108ae246898d002e005448c87bf13a9089e09986c480bb0174490421b848606fc34d4163875e0b3c33d816283ff106c43d8b35158a21a20f8cd4103b31c8444b41d78bfa26fa0d4c5391116187a0d3c361162d06960e48aee833f022403e89bc833b2df450f419b932a34e20cbc0910d05063e03d809e83132aa40878a2083070e3c1d7846882f30e6c1e14175996a2b4a0b8c91905aa25f416d41518ab217f40a88a7d0b0505462fe85590c39051615c87c7123104ee3a88930827307c40f580f88243024c2dc80f8823b2484477840281f72d9c48b8b7d042a1c4a07bcb67122e2df410a868e81e32a54554810f1521036e693896e81ab1fac51a40bd837a245a05ac41b10f62cd4562873d0bf22b2c5b385d5082221fc431407988ae29dc1f682dd05a6012c0a9806a80c314dc5064009801201843a1808480c3002415982b70b42014c03c839712421d3c48b8a0b049e0e04030839a80f3002415985a10e86282c1c0865b122d018604880fa80bb133429140098012248402e806102ce1d1c23a40618012248402e80610e8e166a030c0610012248402e86670d5a118403c800900ba248403087470d5a15e432b818c80f3014c523855b01f6024c3a384d512ca216c09d8079015e195c3134079946203f408484dd00c70ebc14583ec80c302c402e86ad001224842308917028a1d1c26a84d309c204ec1f280bd05220a342d08053049e137453785b70b8a0ebc0ce83810126024400185450616139414085fd06b101761c784610012018c03c805300c2291c02e892111de1d3c4fe87e90ab60c9416980fb166200fc14880930ee6203a02ec917028a0f1c004892100f20184523805300c61184295855b05a603ec146808f01220ffc18580fd01e219a409d84d100b9025e09883f707a101861c785a50b46002449080b50012118404b8ba7016201e402989170eea093c5378c97186201842308d1101aa018c3f48079001224843a784611a9212b458c883481ab16dc4cb80f1021604341d781310276258c56684d10d1502d6284803f0aa21c0c35e40978b4a168c490874f119e243c028811d0aa20a4435e40519242233c02840799692018e03c80091242291c1bd805301f6018c477874708c2))))) (q (q (q (ReplayFast.packedGroup 6 0x30e35a85fd0a6902761d682c880fb01f458940959ae6036c395850d13f6279203cc38106f61d6c3eb4075958a1ed2023c7bf0be100e62268455145100c626682a480531bbc382401788f6123c0148667122e00c40078017007201d43708a50806300c448c84568063123c014848d122e2bbc336866f116a1d6c02385a50226246400082c9009e1efc0184047805219b433784f30c4d00c64c787830d7900a648c85fd091a11ec241848f09d213bc4c68707008e00a418a85a3149a19d448b80c300721efc01885fd0e0e011c01485a3149a245c48c8315091e120c23d80c300721efc024855b132e0ffc0344031813601e41ff82c9009e02540278429089e00c42ad85b7021a03145614095804624642ad816f023604e203cc91904ea2b9a034c91908ae0a34169404789e61d6c2d289fc8053120c2478029008e249c04e40478042007c00c85fd08f6120c2478068805317f452a875b091a11ec24784e909de263401c80790a1211640238087005204d4344891715de073c41d85d90131011e64b8ba7008e2c6404a8b2d0f6a17f42798a55152a1c1c554810f14060524622835706a22cd45628b7516e22e2c3b18ac7113231444f9800b1142114445e88c90906123c6608c810eea0f6c469897f11aa34440788ca304b2279c65c8c8b064e327c1ee8cb514b6346469989b11206155c6a4872109660f7c2c587111a7a23f4517886d14d6246462284c110d630c4433407980f2245a061c021003e0064034c91714a201ac5a6806881171c4c517877480f324644c6848308ae26d403180490bfa2954084801d0072123c2468aef0f7e1c1c3ad847b09d213bc07b80870d72062c1ff82c900f20b2c019816907020ddc0618909048608dc35089730da20fb41f982911162022a07bc919090626344da84c10aae349c64b8ba7008e2c6404a8b2d0f6a17f42798a55152a1c1c554810f14060524622835706a22cd45628b7516e22e2c3b18ac7113231444f9800b1142114445e88c90eb63304640877512fe23546518cb9064e1b1c47c81df0d5a03c44f38c8b193e32d452d872b1a6235243ba8d2715fa28bc43680f710d5077e69385570eea2e9c58c87b50bfa295454a87071552280c0a48c4506ae0d4459a8ac516ea2dc45c58763158e226462889f3190225fc6518cb90016228422888bd1192235466083270d8e23e448c89b509822df435f89e71916352464f8cb514b61cac6988afd145e21b443580f7137e234c3f484590b8626d4001845700c7018c167409b922e19ec1678671013608120e9c66d08ed057e33386c2829307fc55640cb8b1623f452b8710818709bc1358028812b002448c408b8292040a014c087019600a43ad8047091a11ec24784f30bfa025448b8b130422022c44580c3111617f433386ad06521b0c52688d102be048c30d86cf0b461884529871b0dde210c15685590fce282415487e08187292c10785290c36153429881df0aa21a6c35085a30c42294a045c0cb091a123c23d80470052245c58980950bfa120c27484ef131a00e40e786670d5a1b0c52681231176168c0e982c9011605a45358a1081170f541d782a30186022a0efc0390eb6000438d86ef0b4e062c1648291059e1fa455e8117143a2464027817083a717f4000827713120f3c31084450c35073e516835b1422022c13b839f1231022e164803302d21fdc04583d48317007401c875b00021c6c1ff82c900f200cc4cf87f6812b00a423d848f03be1f0c065848d0052123c23d81df122e2c4c241809d0072199c091818b028e29342d1898900020b2438d80950bfa1ab445d85fb0eb6263445388ef027a073c44586ef0b4e210c148842d07f2152a0e7ca11003a04240198079133e03920b4c0330082108420f803082bf199c19b4139928a0b5c024804f059e0a1c16440cb8eb613cc2cb87c1019619bc3b640cb8d6a23c2051c2c300dd027650c80958cce1b0c368820680f3137401c82cf059201042db891680db165c3e08a550cde1db2034c01900d20272014c06d005201e433380870366246448b866d0cde1d6c246847b0906123c279898d00ea003c05682b7009e02ec4c786ed0d7a16dc148862f039e10a4065803080f300a4336875b09e6154408989fc80eb245c2468483091e2bbc1648039012a0844102402982d200a448c80750486123c356847b010e26340d981cb03a21d6c2468483131e1bb435e82910256073c48b4075931a17f438381b3039607443ad84830d4222ec368891714de263c37686bd132e0a4404c8a7708ae0b3c1fa8a42805301d434f875b09e61f7c12180290b7a1ee2014c48d02be00a403e8b13122d00a603683ff059217f418380750d3e1b443ad847b0906123c279898d167200a40438b010596028c29587b9057224641c0804f024203f440784dd0efa245c46188ef00f204e408f897a839f246458987bf013201e20b4c6b511e1057e03a848f0072020c2fe869b0d5a0c8a03ac483091e165c05885a3022624d42e881470052074c10240298ba2051c18d806d0eb6123423d8483091e13a4277898d00522bbc48b4029859200a412181cf14461a82014c087014600a413d80748053021c0f080a302be021c0f085d1028e245c25c8029021a042c5a9868b080e0f5c46786fb1116230c1da844d07c900a610680e701c6009c014836716a6) (q (ReplayFast.packedGroup 6 0x1694284870305510c2e0898551063611640cb87bf107a0c2c148822d122e04d44cb83d10a3a103433d8153053d0c2e48c831b0f7e1d6c1cb80170f42115c2e689190dfa0c2c038839e86170c6c1c082c9061610440908601045a17b4350860f0c721adc3548893118e140214fc4570d75074e16480710139065e26184e0802b169414f84870c061dd464b8c810a0621ec1a885a1021e2aa42cb8a95081601d45ba874711de0c542d285090bee2d9c346800b1142245c5be8987083a114410a8015001a2afc03d867d08fe17e458c8a0310be218c44c851b0b6a23341ad829f05fa33040588d1104b212441c08919188a160c4cb897f194632e419383dd032e2cb43da84cb03a60c54284830483a7279c0898c8b03a6327c16c8cb50422296c26088f31a322e9c47d8d33186235241c14491802a00343a38abf00f6245c33e829f05fa1fa43f044878e8e298c2ed43838706032a0cbc053032d0a7e48c8315053e17b4315429f853e15cc315429f816223bc2fa86030b42169448b83150f9a1f243158015001a1d1c18a85090bee2afc03d867d08fe17f424380910cda074c09a89db0d421b44100829f002a00343a383150a1217dc55f807b0cfa11fc243849101221ebc07982990dee074c37e813505b20f4457883cf03d6090448f816514be1814203429f802a00343a385f7157e01ec33e847f090e1244048866d053e074c47b813505b2000c578821103d6026c1208a5f06e6043448f843d14e218161bf845d1011180e03e89168bf300540068abf031d17d600b891e89fb13f428087e080df01bc16740cb9a2234644d887210966032c1ef45f190de2572094c937028604a22f7c9370251175615c87bf06360c14165437386e617460a783ce80830b3c26e80410b6d173e0de89a28b97005c2cd454f8e8a17d219fc1d10a9e0cfa2e4c8050fc116762ce89208b8b1dd465a44a3888a1cda15dc38f057609d44ef404b8096016c2db449d896a127400b83a3094516f65498c4510cd11961bf8465101116e611d86d28b5b0e6c4ab45ab924210144e98a828b53142449043e7827a0fdc1f34583988a160a2cec3a305dd14f6221853c8b1f146c61888908b07226462889f288970f7422541f19a6207c22bcc917099a1b2a171c2e304311536084803701d1152e37b87850dfa1c622a3c10714f1151659687b50a09148e3468ac6893b12744c6852288ab248401f833f0aa111362268455125514fe1c786608a7b0e5c1dc45358ff6217a299c285059d14ae14583f50469148625883910db1146e45e8c4518a1143e20d873c820b04145564505966a2b12281c0f508362aa42c78a9489ff1d1c51344e7897e0d6a153c089054d1386477874711850d8e1b1865089b305b428c44d784962bca26ac7430f11134e37f86eb115513465c48b9e899f2cfc5a0864f0caa24b2265cb67042a188a256c74f14c10f0e1e189208957247c22b82b30b990bbe49084cd05dd09ce1398ae68937117424d43f3859618ac1f940cf900a033a24dc4cb1011126648c8c4509822a9224bc9210cda0472249c7db13961f62247c4c309620942246c88b0bc21b02244c5390c29120e13a8ae6838b145c0e241378962253a092c125026d1206231828088f71ab44ec447792320b3c054847585161aea200cc970eea327c65c8cb5064e296c06dc6c701b50ff637883fd080228a2237c4c308d1114e30285cc878317841e0443b827a0faa111c999044610ea225cd3111f607c21ecc92107d6216c1ec429d83fa079c0fd84c3096212fc14e8747124110ee24489170006087c167442f898612c43a78250884b06bc3158294883f190429e8636883314fc32084de8823013c48c440f923e1efc2e6440d837a19c2203caf51451100e13d83f512c50fe64878a8687e722cc01443f18a120472028c9210eaa01421f6c9210e8e0142094c2c9073604a21f4c7e90e5d0f5e48f82b304c9017649084af072201721e6c4cd072226d21e3c0af13f10f0e47782a5137620ba14bc4f30566069a14ac60312650336066829705290f0649a8614877b216c299891687731bf459243b78eca17ba0d3c2f3034d0ed6221866a82af13740ab82ce8427084c20684e68393071c0e487be875b085448b434189620d0449043ab859615044a043a9802e1a4a1ccc3b9167e0d441ab8b1912da2d021b6c7ef06d90bfe3a582fe827304e448c43738c020fca116c1b104590da60de8a2483ff172c0ff4367922e04f410280bf12f505262e5814884af095c490435993ee247a19fc1cb15ad00a640c8028866f0acc505432d86d212aa194c89510610c163a28a9685f30eac0e38a1485df24842d6849685cf248441989cd10210b86460892080fb0be403e41d38c0e074a090c6d1024107e644781f885bf0e0431742d583762bba161c2b70b390abe24d8920855b0ea415742a983661af2152c4d912410a8e688864c851f0c84335865d05a2130c134428585ba012c1694281923e17344b4843884ef154422c426f902e1362136c6fd13fd09ae46b88db1259098635a852884ab2d74490425196622482127c8ef0f4d093602680a4844f12fc13b8226846b0fb44b383e883c704cc25f8971150107862ec85730c42186a0efc38f12e6151a0e7c10711fd062e13989de82df06f453881e282d31a744dc869881ef06fc33386d3122d) (ReplayFast.packedGroup 6 0x1a6417586d105e6133410083e3040e13bc27484570f720e042b8894504e22b942be42b58f5a191c15a42f3838e15e2175c6d10f7e245c0e4857885a71fa434a42859242072402e42638c122b42102c91f040a0acc48c42199116098a102c005040a097412388171242059c10c82f3122e23144974219923e205c49084f302ce245c266832a840b247c40b892109e6059c1028457123108161408929040a247c40b892109e6059c48b84cd0655081648f8817124213cc0b3888d08a6215c42c885310a21d7c179833f083e081448b80050f22059c4628a84840b099c47b8aa1041618d2002c005122d06462428520800b059c40b885110a6216442b891f1032206c0898921123215cc002851b08a6002410c8055087213343cf80730f5e1eac1c089b305a60b5c31c828b07c61b4423281bd0db208140c8857c843318d431b8641082d001640b8921037a215c42980731232247c00485fd10b221442ae881b1032044c42b8853000a1b441c3869d0c721adc3cf8803056900161c08919123e00242fe8817124213bc274881b1032044c2b984cd0a36215c42c885310a200140a182050f3e1ebc3d589b30c6e015416982d7051615f2002c3811232247c00485fd102e248427784e909e6206c40c81130ae6133428d885114d6147437d87e913fa222c4948315000a29ac48c8019050a04e41f182eb04320812002c4e3062a0e0448c82cf08ee00141458b330e5a0b4c2b8839f0a6e015402784850c6a157a2bec21905d619ea2a1cac70b1d086610c85428ae71d0c0424299902e0a6220bc4e50f3d0e3620b8153071915c648c87bf0dbe0b222b5c3071671148e40a87bb0f6e0b42290c4cd037a1272131c53104c5147637d8b468a37247c22b89188a072dec55c44e1925629c42f144db922e2df410a8b85165113665d38b190f6a0d5c282824e81eb03d4562893d0b262c12269c16f0a89134655d87b489471bec470857d0ad5074e44f81d2849f0f2c1f888a10d1a093a205c16f08151266634897e892331a4547448798d22322236c8990a35118e44c8c5288c3224428d44259122314a20ecb9d0839106e5ce8aac87330e645b9441187322dd2005c39900150d461a88b7287e30d445ba43cb86a2002a1e0ca0310950ede501885e8757280c5b84383883615c21b9c41b10f503d607a857086d3134c16543598b5a247a1a3c3f112410cfe4c183b6808f011c48f433b8b320eaa0ffc1ff163908b60e8822c861717f436486a90d490bd654d891e84df09bc490429f89b2247a14cc5211241084e25b821284f723741e54051839601420d8c1b1084902de1c8836880ff02dc03f415983660cfa066c1190199046e3a28a6280eb2e9c20d887b06a2046c03a815880531c6c3ac8028834f136c2e1415982b2069a13bc58d1551098e35683c083a722840e941a7868e069c563424f958e0d1a0e9c523068d069e5ba868c832f245c5be8215114505be07a887a82cb245c5be821509a105660058b751141046e554810f081503ee1c7852a81cf130c25882e081af181c3a040cb8fe6165c249407f85ea01fa038c17d02f6039a00ac5a111de247c00b8919023600540ac80710162245c3ad80cb0b461694284831f0f5e1f0c25881bd06b61fa407d80d702ca233c243878b0f9a03ca0b2c0b111de005448f811b1232056403885a30b4a142425883970fd203ec2fe87af002e1d6c065827b02ca1f3413382990a220a44381866d045a17b4049813506e60f441c1833a81af17f428480870eb61374167899700920e043f082990a221c6c336822d012604d408180d712bd0596284839712321c143f082cb0aa20e0418d822d026a0f4408f845703a503ee05888ef002a247c08d891902b2245c03885a30b4a14243e184b1037a0d6c3d783970eb60c7c1348787115e233c13180f30f420e043e682910e06265c16582cf045a17b409a8373094602a414f40cb8fa21f2c0d387af01e61e1a038c11b0b461694284824f03a219b411681350b4a168c28481970aae2aa407a887b06a2043c2cb8a95081601d45ba868d001622845be81651632280c432841d08a2163c2fe87b5122e046c48f8397188a246400b8015192e02646a481d10bda14742f48573186212445b3840d14d234444488775042a0da442f821100e2218c24c8359187223245968ba7189a233407d8a9d158232345478ca5193e32e465a843f08e216cc1ee8d1911f634cc0658a2f08da05bc660424f8b4a168c04c416f834e32020b2c91f1232005c13241598b4a0ae43df833f15b9046e3ad811b0b46169428486fd123e0e5c48c801501620c2c3df81590b4616943ad827682b3093c28882910e06024c0898551127608b42f68197026a21041e883cf02ca110428e8383128a074c0ac837f080e297c36886a1048605bc48b438388820594231846108ba101c52f86d10c72183c35042778dda1dbc13b430b8b461694284831b02261c0c154411b8b461694284891f123200542ea8919123e115c185878d07060e0448b85a30b4a142437e811b0636044c154411b8b461694284891f002a02c40e982c908220b5c2db811b09ba0aa4248c5a30b4a142408985510a3a065c22cc1bd06b50e0e2d185a50eb600042a884590edd074e48c82d3009e074a185c3810b461694284875b0dfa247c1cb8919002a23bc058830b0b46))) (q (ReplayFast.packedGroup 6 0x2542948aa9122e1a341278ac700ce2954350869b152a16b4368810f029211b461d84630a36246462289e714de313424885db0eb6115c02887d106f6114c2b8812107920b3c148879d10b60e3c4da4051992e168c0288cc1192e328c4768d271ae603ec06d892081f734442ab825911f203ea028c2cb00a2330465188ed1a4e35cc688855704b223e407dc5571982349c3ba8cb9064e0f746988d411a92076206dc88b03c1019e017802b12420c1c2a8806712321d9c008800f001a1c6c2d3829108ae0b7c2b8837b0fc21fa2030c88b128626cc03082d080cf05b449080950c1614a448b83070aa21d9c016802b004e1c6c06d859713d60424083891901f6019c410871b0609019e33383070aa21d9c336866f037e02fc22b804100ce0c8409884e711520a4c179890b0f4616543d783b1071213dc2f240fb8e361d9c1c0837b0fc21fa206dc919012a2484305869d0da22e9c0b6817316320d5c2a283f10d1a2b1c1278667165a14a45548b050f6a2aec5b382eb08da245c10a8b7d1572266461d84630a360c1c2a8866f037e00b4015802f0ab6325c51880db010e12fc2bc80410792115a06dc71b1a2230ec49087671ae63204376877508aa31144f385f71a4e313464584910aae329464f88f9197232d42388d4907ba07c205fc45701f50256490816d163205cc5d3802d004e0c1c35686b5012a15443b3828319020d5c2a283f116ce1a3456381d316de1ed45968a950a1e0bac2368921122e08545be8ab9133230ec231851b0aa219b43378775042a2d9c54a850f1572266461d8c4513ce31346458491194a23543ba8215152a24846b9818d0dda0264554810f153a325c437886d1a9209fa04acba702da2c641ab81730a8a0fc43568b670d1a2b1c0e98b6f0f6a2cb435a8a950a1e0bac236802d004e182c38380f11876118c28d8095174e1ad435687b512421c1c0788c3b036e043c5548a9516ce35cc62289e7189a322c2488ca511da1d3c2f38d49122e2df464b8215153a1dd443685f11972036a04ac027005a090c0b686b50d5a05cc305870702ea2e9c58c83570a8a0fc45b3868d158e074c5b787b5165a2a5428782eb08da03c461d84630a3634440da8919188a058c6268087097e12445a18c3106c2330418883191956235412c8c45071e325c6518cb9064e025452d8cb5193e323454c84c1026202fc1e842838d22021c5a187f506c20c9213fccbb196a036e2d9847101b506de35a89210e0e043c5d386ad0f6a03c45548a9516ce35cc64080870e9e179c5a18c3112ee35241b083110e5233046558491122e2df464b88d5042a18c46518c8d080106d65d3816d0d5a2d9c0b98b1906ae15145b787b5165a1ad454a850f05d6182c38380f1187625da04acd49012905d6083847282c718040b681731242182c016802b005e0044183817505460e3c21c843d02c617d42ad416392421c1c1c7874f091e0f242f48109020e042c26e8131012e09fc1418917036e058c32281b48beb168c1a342a382ea2e9c0b686ad16ce05cc58c83570a8a2dbc3da8b2d0d6a2a5428782eb0c161c1c0788c3b188a31341f8868d158e118c4f384911902322c65281d308da146c68885f71ae6325c3ba8c9f197232d42388d49054505d65d3816d0d5a2d9c0b98b1906ae15145b787b5165a1ad454a850f05d6182c38380f11876311462683f10d1a2b1c23189e7092232046458ca503a611b428d8d110bee18046b9802d005600bc210842b1a9205d46b98c811a2217dc2fa89210e9e123c38383c90bd213741ce41759a4e155c47c8c9703b21dd464f8d41197205d22facc81069e17d2300c91908ad17de61d8c4513ce31346458491194a23b421f8775197117d664b8cc10eea27ba2f4c5b7122d178e1ce87328bb70d1c2d1869a8bab106438043598b422a7a009c91f0026003c0b583588b9b1ab44ed45c5815a01021ecc4bf010e139c098820f07b10fe61fc89208b87008400f801904861ab4035442598721092029c05500a516b60878a9515522e9c3da8b1916fa1afa2ccc7d90572099448c433d8b161c4419e8d190b8a296a0ebc6ad03ad0f1e53584dd078d164e61d87288b1b110c54440f383ce03cc27c40bf817e2d42260c4c11231146e28d84868b071ed45828ab88af3083c2e0457381ce063a2afc7b51571147624c851b988a3132229c37b132d107e3ab864887c71b342fe8a7487b3086c0ed43c595761ed2033c38f01f60ebc167813d079a26d41ec8a27037e199c03343718386072c337837080b7016c29243b78da21a721d2c38f12c50e362218963071d03ae0758694870706fc368869882ab05541c6433f87062b1449e85930a1d0cae00a872285e719140b142eb95b21be420d82d3842a140a14ccac513da03d2138c7e70fc5097655c89ed076d096e25f8a1a840f0e9414689e2840b115c11a42019116264a06cc0f501b22aa2002c919000a245a029c0530c65001640b8921037a001448f845702ce080421c8817124213341e286d88403205c0028921099a247c0e48298800b001440d82051032044c31584930fd1001648b8817124206f440b8921123e0014049825b1032206c10281130bfa1a6436882f3099a115c10083e3040e097412383150f720e043c8857105ee0b4a103c167102e248448f8005040a206440d8113062a096c12e85fd0126) (q (ReplayFast.packedGroup 6 0x6a228bc51706d5146e3b786e4889311241e783d5029e102416745198aa200fa254c3af059e20e42544177875e05dc167436d96ce2c641b683ad0df10bd648f801705e913f627e891e84fb015413e44fd88ae146216bc62b0609012e024804b05ad0e3637e838c83c315640f0892c89ef231c47244e38ac2256226dc587124112be5b38a9900460064260822f095d040e58181030046006411786f8895f293c318441d8ace0b42169cb2905a6107218cc3190ba500ae487802a87bb346c1ee4261922e09843da447386e61512238c4110d191156554810f06d9114e3a183748843108419f42a185421ee2225c32702da2612223c86d0801110648f8919001106b60d6888706d510f60578452884327b4282441786de0f7a188c0f513da0c420e2c6d10d4106b60d685dd038a1652205c3d10aad0f2e68c83ca880332d42d943eb8e5623ea1eec72b1a650f461ee88fa87970f7469943c7994a32ea1e2cca311c50f061e588a08017002c45043b19ae6241a1d5cd7310f10ea66b98872874b35d448343899aea21e21b7cd7510e503ce0fd80f2856b1ea415a4219835e0862171c2e30af908b60e1822c840713a4101436d867a0f020d8c5a503610cf619f83aa82e72aa458c80f5152a05ca196c5ff15290c462058ac484e31ffc13843018b6a235217fc0c701fd0bce2d080b114dd0a0e3f48282832f002c0cb42eb952a0622151c55f1331080e223832c8047008c01084c0803707f41018a688033006400d84c08533216c1f5427b8fe209ea141c7430b9109fe3f387e084c32b6402d421f8b7a322a0f8cb3505310786443861683b3199c490406796fa019c48b41d19576136a0c5c18b059106de560849082eb1d1c47a417380b60eac5c2416d962a040a07ccc3901f1019e55d806682c72aec56c40f988c61472060c91f072e272204cc58b1a921c42020c9170032138a017c3af074900b659684d314420f12015c7471185009e48b8b7d042a1c32008c00f018212bc016802b005e182c3f4809902c613bc27984e908522d2448c80110b2e2954316847d01f206fc48b8a3105ae0f242be8041010e1702008c91716fa05b40b98b1906ae15143058b2d02ea02dc007809902c613cc5a4805113ce325c3ba8cc11a2235d45d383f10d1a2b1c00588a108a211b46228b151876146c46682591a9231342488ca319720c9c1ee89e51a32296c65a8c9f191a043c54a8aa9123210a421084e909de1d0c3f480c1095e00441cb87b5005a00ac013802f060e085454e8b670d5a075c2b780f90b4606dc0e8871b131e27ac4cb81070bc506de08988070bae1a8435385950a3e1b4436786430aca06dc3e6851101262d6452f8a29146630c454c41b78e861f8455e84fd05be0484474841681f3182c249871b0ad502660608011001e00b40158027060e182c00a81b7149a02640ec8551122e246412187070d3e06f44f08b010da20ea40fa855b01f1058e0078397122e15d2060c9171a221dd464b8c81174e05b40b98b1906ae15141f8868d158e2cb400588a108a2182c183800f0b1e16d44668c45123205d405b8b150206328c65c843f0e861fa43da802d005600bc060860b060e003c0088919005a00ac0178015149a12c40de835b03b2170c0db85510e0e156c02083c908ad03066ba816309e610a46608b491a9227bc02885970c5a030423e8b7d0e3628c41e48a7300822d9c10f870c82c7003c1cb8162836f1c6c0db41d98d36195c2a8866f0c5606de376815881331ad447887c106e215443768098836b12c405241758a1e2c1454a82611551058e48b8574828b2c143668aa8820727c424c40fb842a269a05bc7b5157602da06dc8930c7102de5d3891716fa019e5c2805b842a1be2008c16d16320d5c0b9854507e21ed4596805b152a143c55d8233001622845d38ac708a200446ba85571a4e003c688806709e633046a48b4915520144087814908da30ec231851b187631144f38c4d192e12443ba80b680cf019c48b40b79946235465c8259064e112a04acb6705d501e62f88a5a80cf003c00883970ae9016e3058917001e24641e684570d6a14a42668a55037e165c0088397005a00ac01782af14b21d0c03187b90702016a008c00f072e00b4015802f060e182c00886b50b2e1f04478860d06e20b2c48b81bf099a29ac52c891908ae1c6c03c806300b7016c2db40518b5a245a008c91702da2c641ab81730a8a0fc43da8b2d152a143c55d8233001622845d38ac708a2003c016802b004e182c008800f099a005c0138051037e246405f80b7068a0f1a028c02d0056009c305870700a2041c04785b702060d0c3688a6d145501463058707001e13341cb80511231004600889a900ce1c1a008caa9021e133454a83970f6a2e9c58c814908da004436886cd0b5a30ec231851b123226d45378c97098230ec66085571a4e344462289e7189a12446a48ca3186223b454c8259191a23e464f8cbb064e0f746988d410e4212cc19e83de802324640af81bd0962019c35085c304861c1c1ad8017016e1d6c008800d017e13742e289eb13f224241bb82ff06020dbc0a2844106d9019e0de84b106b61d6c337866d00ce1d6c4d04067923202fc26e862b13d501464da80bf06f61712007c16d16320d5c0b9854507e21ed45d38b2d005a00ac0178011001e0c1c006860b1242) (ReplayFast.packedGroup 6 0x52c02f412992320a5c66081291a221dd45d38441165a1b3455484d308e22b1c622805b162a05bc127858f02ea096400186ad0656075c36786c9136e1b44023856f00a206b455b805f030a261419383d1099a0e9461883df06de00f41e58a5d193e158454c85e514cd0616618849080bf1d0c69c8d3b10ea104c43b84150a0213741c285110162017a0c0c985193e121a0bac9f10ac905764c2832713ae00f41b783df071223e412c89f1078904a6001857b0052044c48c829701971fa43a186fb11c2124c3dc862b069a1e442b140a989de117455a406f850a0bdc2428937072900c65968582800700c468885e9198201bc3ba8c81192e2e9c2208b2d0d9a2aa42698471158e05bc127858f16b609646228b7d136e011c54a85d7015201bc48c83cd017e137422b83a3099a1b34368801700060a0400982b10f7e0ffc28940038fd2075c526817505e6000c03140a9854617d2037c07d123200c464b83cd1a2217a46608441136e043c023806f08ae0e8c00b80cb05ea02a414040cb974e110459686cd1552134c2388ac702de093c6188461152a325c2ab83cd1a22349c5be8b1903ae016c02887b510c21dd453384250b26159c111825911f23114299406f81960b0c037828505ee122c0948484819733045d38b2d0d9a2aa42698471158e05bc12781d700b601443ba8a6708da118c2b382590bea0c9c4c281b7188a2ada054c2b1126d0276054883e80df01f416183a3099a16740e381c912361214225809d04e6081c2508a77063a0c5c26e81e906261644275821b02ba0b3a018c27b0bd2330448c8d27174e110459686cd1552134c2388ac702de093c36786c9136e325c622858f00de246401882c3084500c60188ba708822cb43668aa909a611c4563816f049e163c6228c970bd2330469389b703ae11ec246805b00a214dc58a8ab70fca15942b48a69140a06dc13583270d8e23e41d283df06de00f456a8a5d193e14646188a9880df320457684a302761dd43f487430df623843d98a9516b61e8c06881890f561ea415a84cf10fa220c0338b0b00de30c413e406f8e86115c1d18667002e0a042cc83370b4a1e3c118404781961abc38e8658806301f42f4891908ae0e8c26686d1002e10840d9820305020ac40e487bf126e0d9c0188143008e197c1fe89e304120f940c08185059a0afc03741b38eb6199c13d86c9136e06cc44585e1149a2c2c2d186210c86243c1188a53065e152438d879704fd0a1602e82850d72246a2f4c91908ae0e8c26686cd0da20dec057843d165e018a232c4f30e720302210c25308c90fe61c484210be1071612181c482bf057c4d485e882472484333812307f2168c526427d81f217da0f6c1ed03ce041c53785b70da209f22fbc9ad130a2acc1938c9f0bed17fe19385f59a4e155c2fa45f794ba17da10fc21f078d121e1938a5d090d0f1e2ab83c6890f0f2c24345f78d8e2b54243c3eb090d17d647c89d7090f0e942fa4099890e0262259c03d096634f404cc09907bd17d601e85f186de0f7a2f4c6d114dd179e62289ac832b01540ca45e5817a29aa2c8c0b10b2e284a195c667065616422efcc310af90efe1df823485ff2c4c04882fe88770fdc21d445b8c82116c2ed45d58bfa1b342ea45dd87fa17064bd8205027a1fe2041c08311fe03941218a3c88d714ec23543758bc2222c3f486fb0b920dd22c1cb190b0516fe3a185be80b72df448b85c100b5176e29b864112f217222e9cb050835018e4da80628a6709ac54c83270ac2275c64f803d05f2174a150c8050541054e0a985328baf2aa42698b2d03121ed455545d3921a121c69e809907bd103e48f8457081d172629b89248ac71fa42b1878a8ad323843f486fb0ad1088e0db8223092117062698b2d16321ed45828aaa8b7b1dd457c459192421d3c2c845b58892101a225c28d01c104961cd893702490a8e082844a845f08bc15145b3956616b61178998886723ac219458b807a155a20bcd3d0aad0f1e64f83c7064e1b1c52e83eb15aa105a2afc9d70079002e1cc800a8a071044005437386e610420f8c1f10821106e0b1805b0a06106a117c023003208ba135c9850ee9080613582008653200c19440b986f602e42af457d8b26087a19ec7750679133e26787c513550e1e31a899d070d108e1d381908447008c00d8222882f00f41c48416884334f42be43c5992e0f12169c16305a509865b38260833b07fc0ce8c3b08450dce1b9842108e507c6269816f03e112ce6a184b28b0f350c5a5457d9a861c5a1d5cd4107550e266a08388807b35045a5403b807a00ea2bccd1b1a5915d668c88fc88c730ec23143a59a920e921d8cd490761121e6a48870878b121c1e2456b8b6a0f122b3cb271199159624388cc867b121c46a4233867a08ca248c5bd092115862de8c8c8a332b04646443182ce10c2268c2430d350986268826089ef1464490409589a20252025c04b12310e461c8891e83531ad40d443bd91de0ef212ec4f71241086612e8534836706cc10c44d1862213422acc9210ec22074170402d805a1562188c31108e506865968630812b02540d0836c86bf24841af882e8abf013c090439188ae0e3c140435f93a2204a17cca5d0ee9011e17c8046834f0e44266835f034d0f5e27983d68ab32e14082451d95b60f1a168c8d905a106a631e85df0bfa)))) (q (q (ReplayFast.packedGroup 6 0xe425b818280b7016c05f891880b7016c10181fd1231016e221813300b6127c0598921098610bc3a1866d0cde18ac48c82b303fa02444b1811f054a14241bd85a505b6015414a4091923208ec02d892101661d0c2cd842f037e1fa426186fd13fe1e6413a866f0cda12dc2218091126e17bc0fb81eb03e60de415282b30c5602844108431086e071c1a7844f15e502ce22181330ba211a2048c0bf03fa080c02d89210eb6166c05f81fd0406016c490875b11de02cc0dd831508860acc050818f091e12dc07387e90cda1424410862b031a169423e809105aa0d5429884391282113c0ca420382ce0e5c1cd8921037623bc3ad83c30ae507f615980110e9105ce05f8443047625440b98a3b005e130c13641fb9552043c18841f18f32076c26181bf102507b644a843283d31d6c13741c9879213720d5cb670355071e4b0833a83671ea44008510835b12c45828b67122e2df40138459095d06ae559822f0bbd06964c584c10f5e09a43c384c30349069e0b1813a8303245c2668a6a82e702fc052416992760e0a0aec2670479053e07a8b2d0f6a174a0a3c4c311a61b8209dc3ad165104a65b3816f06a2134c3468b2d16321ed458282d280e30cfc55580710a1d036e0048b2c8197020408380e2811b0e3c5648a1308de27fa03bc6fd02b501d6057836101c501c62208b2c80df143c5828a95167a2aa2033c4b10bf1017648f801704c9016e482814f0b19014e2bc8587082e0262023c1fb03fa1072014cb1906ae15142fe87b5165a2e9c02d806715520cb42874013807a155a001c9170006247a003c6cd0bfa1612001c5fd000605a42d285a30882011c19480070e361f3431588070bda1a8435386b100de000c3508029008e1d0c3f48681045a215c42987a6800f000c00380290196011c48c80130fd21d0c1cb81b3169205a405885a509b613bc22b8443157a014c403805c80df0dac15a80da80a7265c3a187e908820c14376885910a22a3402986330c721ebc3d585b70442192c147810b020e043416784a907f6227202ec7430d420ee409486871215004e0038919072e13cc05782b306f60e4c082801309020a0411f844f06ba11040018007008e246402e839702d20d642d185a5002a1284252889d1452092c2db82ff00aa038428a895a808f00a409d8c451982032c48c83cd017e137464b8d110eea3204003800308822cb45d38b49008e2aa454a84d303e2062403a806f02d202c422b84cd08860e5c3a184410cce005c25d82f50d4e099400981c9066e1efc1c08803132e16dc0318055059a023403b89e308fe01c40a383cf02ba18ea037c68d016e2b1c236816d16b62614037415d8dfa0ad4546413b92320f5c00340cb80521d0c37d8a8d0f6204ec3f4800712320574304860707e618ac26683a308ae0f5c14187e10702032c058899714a2018a0aec02900061d0c3f48955025319fc34286a0820b0d4c232406f84b217fa02ec253093500a648c80070586108a003c4410bfa000c35686a10cc619943158667037e2cb426c81d7174e325c48c802919021d0c1ba8d1100de01742208ba7165a13642fe80030d5a1a840df86670cc619943158c97123200a40378329056613cc3a187e90bfa1ab4350866303ae05a42b781130dda001a02ec441174e17f435686a10cc6199431582831552016c3ba8b2d16320d5c3da850508e22b1c26c87e90b1e2d6c3a187e10702199c0b481810162044c02e8304800f2a3422981ad0a3e190422d8677043a001a037c5fd03ae1d0c1ba8d110eea1fa46408b2d16320d5c3da850508e22b1c0378cc1050631142c78aa916b6016c12c816d130a0c9c2fa406f88ae0e5c15984f3034e13142ed4029800617f435686a10cc600a43ac806e805300a422085fd00061ab435086650cc605a448c82970226075c194862b0fd215bc37683050fc21ffc428884910a6216408b86390aba089415582b514f6184429186790f1501be089869c80bf2adc0c2405d932e34ec2e388f3108a07b2014c5fd00061ab435081bf0cce246414b8c9716fa043c5d38d27079a02fc2ab805d0eea137434e8529008e02c40b98441165a13645d38b1906ae1ed42828471158e11b42fe80470d5a14a4028846319820c241868c4501ca2adc29d818508f634440ae4003992e1104001891900de00a409481ab036633043ba8ba7165a1b3455484d308e22b1c6228c81136e011c54a8b7d0bae04140b68985064e34440b7824f0b1e2d6c12c856f00be0f441d283df06de00f41e58a5d193e30c43a18c81135a2acc39f814b0a7a2a320d9c015149906ae1cb86d1123202a400186cd056613cc1bd80af087a0e4c2328281018229bc58b844f06ba0bfc49b8483059e06ac00a8a4c83571284252889d145208e410b81aa825301bc3ba8c8108821b34554816f174e134c1278b2d08e22b1c02d846d16b6000c356832b03ae00a41cb8d110e861fa448c86cf0d9226dc2b781ad151a1bf42ab818109e612ac008812883031dd4660804704b23114028816d0bbe0602094c457072e0acc27982ad098a246c2ed81a681a331140b6402980de1d0c3f4800308821b3c36489b70af600a413d8aed02761bec470811307e618ac26a80d10a5a0ad42728893110617ac31b820b07d101be64b891900fa04a4161800300de0054526405f90ea1b3c36486cd0da2) (q (ReplayFast.packedGroup 6 0x2c405085a10b4a0e3c04b8099012e16841c785970056216c058802109e6000c0de85cf09620ef41a2834b06b6009426e80bf1231009617e82fb096227e42db802509f605e401d809300b219ec05f8056813324841a3837d013217f448c80bf136a115c1bd82cf0b6e02040af84f50222013c36886a10486032c51d83630e9a1b7204cc10707fa170448c40978b4210f448c4093837203ba048c11b05961764116402b8056002448c402b80562462046c7b5165a2c642d0859715522a5408781fe80571684087802b011a024421e8916812302c401589210fa6204c261835f0b2e16842d1882f0b4a14241b0837b0bfa059c3ea87cb0fa2245c05f806b075e178c1678205088a0c8404b8291140e1bf40ae408d8fa60d7c2d1882f12421694284855700422c642d08aa90f6a2cb45d38597152a05241ab854508221a34563805108c630c42c984911a4e140c2a984611a22320419e857d0b7a10fc47c83b107be0ea401e89d7011a325c64f408d8eea2c6a035c1cf038a2cba015c02109e6246414b8009005613cc00a891709b500ae693877518622c642d08597152a2aa41ab800316ce0d44087823308aa04ec5d3836d084a320462289ad09322cb4028857d0b7a0f042a9846d067a16942d18c97193e2c6c363808d0aae23e4035804315aa00f404c8d3d121a00ac688408d89b6245a015c8cf005501ae3da8ba718622c640d6405b95aa014e4808052808732043ba8446807f0b9408b40398a361e9a017c66d01ad0086010892109e6047c060802112420e5c25884f30e72128448b40218042047c27e89188043245c06384ed09e2110c0628743085600bc01f8043047604cc16a805b126e0084084810b020e137405281bf00710086062891700860b5449b87e9005e008404980c7069e00fc30584ed09e20d240578743023e01ac2cb891900d201240b981bf07061c1c507406b88be0e340464043818e10a448b842b005e234c33386a30876029c5418b07007e13b42788349088603140578743004201ac3ca804308860ff426e82350576046449b83d3033e05ec0be80dc8087284c0448091137900fe01780c7085610a40b58917018a0b5449b891908960efc1cf402f814e143406289170e86031c2e582d5126e1fa4099823b0856182c276834f09e20d2422180af0042024c02d802f0b4a1c743f185bb019a00fc0df80a502020154076852f132100fe09980af0e860084049850b091e1b442348043141e2cbc2da402f8e86031c48b805b018a0b5449b80010856182c276834f09e2029c057802101261544383802f038600fa017c88905961b441238043141e2cbc01740a58212043426e80a5147613842618089081209e44b140c7818e2462066c1a30332135a063c11f072103161aa81ef1231029e08284f3015e047c48b80c7162e2462048c66b0806055a035c6ad0fbe168421e8918806b06fc535402f818a1372010c917032a24843ad80910042204c42d82e702ce09440538037006a24fc0f484ed06aa13c41a480af05aa0e9c164802f0eb616c448c8279073d00be065802f054e284c0598918805f02bc02d822708862b2416783e7005e17040664021814e00dc01a893f012207a41a7835506920654490875b015e130c010892111a5008616a80df003e00840838081019601ac2c885b1019e1b744078b2f000205a206fc4c308f2060c46240c5888604bc06284c30b6a0f52062c443076a14fc37e890a814f02440f484ed09e20d240ca8921015e08ec2a380c5054e016c1c780a7021227e447886b4814f0b3c0538341039a216c53540cf8b42244406b80ce814f11a409984430476151c1678449014e101c0c989f90c162952062c23b0a8e24843ad854d01be0534074872711e2246405984c30266276a059c25105ce204c0b3885b0bb902460f484ed069e0d542788349032a24843ad80af023e06fc333866d0cde08ec16a8127012203dc0ca81e9069213c41aa834f09da024449080af0eb606fc333866d0cde0b5409382a70166130c0e389188167248404387e9054e016c044866f0cda1d6c05786db0b4a182446c80b3018a13e207bc54d01be03dc167891900b60b0c1d38479031607aa062caa713f102464908667047619bc33681bf0eb602bc29d80370122022404382a7018a016c0c687e9014a16dc261805502b61b6c2d287e9124219b4337862b0cce06fc3ad891902e6250414982a48123248433382d5015e1d6c0df866d0cde049c0998037006a08ec07b81dd03ca0b3c261820d00b602441d3847902aa0b2414482051231049e11d862b020e22dc04085470196049c2c8853b006a1fcc16487e300022014545894081672484337866d0cce06fc02d823b0eb6165c3f68919038e06ec261829d059e28ec0b982a513fe0c8428486f505a100e61fe8039016604f414c41e983d224620f7c11f072107ae22b823b119e1d6c37d8a850f62294408f87ed083e194c4ff85b10b5e19b407b862b031a10f423b873483d3047c1c841c78cce08ec337866d037e016c05281bb831a10f20cac105122e13cc08f80af032a031c58b891881ff2d5c1f140c78e86000c0de823b09e6047c3fa8343072e110c2e784b112d6027c29e893903de07d406389ff045603fa0cac2d5037a13cc48c82c304ad047e159891881670d040c1409183d2248201cc109020e) (ReplayFast.packedGroup 6 0x240409740dd986231144d64083823205040b8407381e6245a01fc4f70d9a17f406e86a90d6e00fc16385070afe150403984df112618f428b85d50be6020c427825d1259004e68883cb0816004c00341e9821e0c445d380fa83cf144416f879e83cb1d0c28087dc80b31ed402c41dd974e2d9c07d41db8eea2baa0e6c0f90601066e64b819a83932a642b0805c813f04cc11d8971013d036604080d8838f0ba4519822912922d4a0e2cc5b0e3e0692096c023003204b20ddc7750601026e640809a83731dac3bc8812836b325c4c24051965a0142038c7b516fa2e9c5b386f901f601c407a8a950c1a2aa20d9c13b1566008c00c817a835b2e9c6188552805b2e9c220802c834f0c9c3fe816a8347217442b82e0833f06dc135419b8ace1dd20ccc021198105ae6888d270aae05aa037cb190bfa01ba07dc91716fa03ea0cac50f04ee2c120c9c91d0305063648c867b05c611d20c5c381100a265a0c3c28b08ce0fd424a4183974e1be20bec0c3083905ee0de81b482ef1a7c34e81bf048609320b9caa9021e02d206cc21103b5032e06580d9102504be2bc812f0aad05ae47c855f000d02b61f5803d000d014e1c08053123100ce05680328247000c0914029888200a2015c02b000616aa0b4c00303b22a0a08fc003160e2482003c007023e0ec20a1c2b305721f62023c1e7008d00be0178920812b02540a1415f899a13fc490415d896210bc49040a984a602a20adc0a7092d056600185fb124105565268920829b000c202414996ce069a0a3c68d03a6150a0a2cb19029d050e5968a2104c1001e1ef83a9000e0dba039c073124100fe01f89208277001c1e34139800e087a097c00707f1049e0f68920823f001c1d2411b800e136a08bc37112410446003859c8213152c4904107854e2482082c00705dd0406256892080db01b449040ff83f2248207bc18d124103ce00382ae81df2a8c49040ed8c262482074c55b12410396313892081c7169c49040df9112248206ec9f512410366473892081af274c49040cf903a2482066c8211241032e4638920818f232c49040c58cde2482060c74f124102de40f8920814f208c49040a58cda248204dcab300b90266490866f0eae094204bc47309a62a5455486b50a5101be0a2806e810715dc0d940738e8e17f436685510a82137c3218a370d521adc13183870832001c4d288ef0daa139440085f3125a215412e4067965e170c1db4007800e247a02ecc970eea2aba02dc38106f61f72019c4dd059e00cc0724007922e001a02cc0d9165a2e9c0a7841b15521b340374031963203d45b38b2d160a058c56f8b7d0061014e35d85250516012404d403987fe04e42b882c500b1005e528810704220c0c16c8082802b170c52c4007802e13340038003037a085402e8b19123200245968c3106ae15143a385fd00da2a5428780b70fd2019c2f3810f0f6a2e9c0788b6706a21a345638425030a074c230833d007200546938c450eea10845548cc116fa18c42b085bd064e1b1c029808f110a01cc52e805a80a72e9c003800316ce017458c835706a2246400485450d1a2b1c0e98c3108c21d1c2fe806d0f6a2cb43f4806701e22a5428780b7084a179c0c2833d042a2aa426681bd021e2df431885610b7a330419386c7030200e400a8d27188a1dd4260888500e629741ee8052811f0844047831f0bfa06f41748a330036129c4d985c305b2165201ccc450eea1d1c2fe806d0f6a2e9c00187e900ce03c45548a9503f22d9c66087b9064a2df40c087ff10061a6418586310da2158402085bd09820c9c44286c714ba01cc1ee80531a4e0f6c0cd8d1107d600e2039cc970115019e2d083250e0d017600183a71232017403387be800f24641598457099a0e8c00b80af06f6000c0de84b10b9e0d6c003843d00e613ec027805880e7050c049821102ed01660e485b680af1eac3d680fe807f23bc44a86d4800f003c003802f0cde063201cc575096500d635a8488801f245c2d0800e804b1eac384400f816200940df802b001e12c422c839709e6246421e837b006a02fc00a82ae806b19ec26e80930b6e013c26683e0801f003c21e8918801f00d4688810f155200842cb8a95004a2e9c015836d16320d5c07a83f104662b1c10a8b67138a24845be82191332118c2d285510782114423687d5001e0d846188c810dda164c248857d0eea05641808af91a4e10fc2ab88f9192e327c58d89d707560f7c01e83a8801f169401289210aa200ac2cb825f037e1f4c3e587d10072003c01f835b14d6130c42d8a2701e60a4c14d8781071601ca01fc03901621f543e98025037e16942cb86910d2e24842a8800f0f960b3c26e831f14a227e43d8803f0dfe1ba41d988a90f1100fe4d98187028e1bb426a400f86fa0e3c012802b0cf602842d289210aa200042cb81bf0162139c04384bf00fe0b3c26e80e301260b2415e8a5106620ce411b800f0d16113421a40398b4a009449085510fa61f543e8803f1152229402b87030071015e05f8918807f00942d2825f0fa600fc05f8918807f248428482a4806b1f5401289210cda169412f890f06d2154434b86910b2e1f4c3e580b10042233c37985591156246442d82910f2610b401a82b3087a0d944a2803f059e137418f846b13f100ee2a889208057000c0ec4025922e165c2d1802b10b6))) (q (q (ReplayFast.packedGroup 6 0xee001803a80c7000c06b40538006033a023c0030199010600185a8807b000c06340398006031201ac003018100ce00180b68047000c1d0401d8006029200dc00303b1005e3bf8c97011e004200acc8101f2076a008cc9704d500365b3891716fa08540c94009986202f40d08560800f002423940038006003404380070476078c48b400d990201cc0018b6716922aa40b78351078230c448f891900221a3445c810f188a1dd40038cc1002a165c54a801b122e2df410a801d123a08645d388bf1652060c00b8999012a07340da8a99064e01e4363800d145e325c436400d87ba003469380f2801b003433980ac803b000c0de800d0df61fa43a1823b0046006409681a50cf6130c04084eb0f622a1200dc18901b5005e3bf8ba702050056039891f12321d0c00387e90b3213a427787b9010a115c48b84cd000606f448c823b096225440a8896a800f245c0398b4900062d9c58c8aa9174e11040a78c3100e6000c5b38b1906ae0d44554868d123e001c5d38ac7084a0f0445c8461192e021c25a810f037a0104006888b0bfa1ed466087750e8624646228009135a05d4596801b0c560c6c2ec80350b92014402f81b5064e1b1c00b82b9123201f425a81bd07021f342668457093a060400a82f70071005e3dc80b1099a12740c88309002e2a5464b8073000606f410a800d16ce33045be8181153a130401985610116007402e83dd03aa02b200dc073123e2464006888b0fd21bec19987430082124c3f080b10702265c00d8929001a01cc1f985d90e861fa43f087ff1006124c44585fd01221a442ca80d50c8618fc2c482008037000c0de84cd0746115c24e811100ca018a003caa9042a001c3da8b1901ea000c5b3891f123200245968b0502c6060a003c07300062d9c58c835706a20f046188aa90d1a22e448f8919001204a42308b2d188a003444587e90df60ccc3ba8aed1902043c10a80410bfa1ed466089ad0236073464b81db064e1b1c00d8d270ce60ca41f985d916fa00d454a86230afa01741f58007007a0f7451784b110da04fc54c401b80e6247c48c80090fd21d0c3ba8c81001a222c2fe8c310006330409c813b03662acc121801b128605f4028404180e6247c2d1875d0f72246448b80a9000606f4006888b0bfa13341d18457016a0034039875d00e21fa40238a950f6a2c640e581c305422aa407a800316ce168c3dc8919123e00245968b0502c60d5c1a883c118621a3445c812908c2124c0428775190219cc48b84cd037a0854622810f035e17f46608b7d0306046c0e684cb036a15f419386c700a609242688ae10082071454c879b07d6001c01e83dd174e1c52029c003037a060400686fb0fd22bb448c891f08ae13343ff8803111617f407582c10f021ebc3d884c311b601844d98a510d5229f402985891126027205acd27016a1fcc01a8143008e04d425a8105081a00542748150816b01cc2d1875d122e13346228c3100062d9c58c835706a2072c0e182a1155203d434687b5138a05243bf83c1117211840de85fd198202d425a8015192e2e9c0ee8027030226b402f84c1078a067c54c83270d8e158464f82f9028902d6039800316ce2c641ab8351078230c43ae81cb03860a8455480f50d1a22e43da89c50292118454a8917188a2464087891f198232043ba8009016a0c045968173135a2df42658c970271011e0d480470186138a038c073001a19cc2d1875d0f72246448f84570746245c26681cb03860a840548003037a08545b38b1906ae0d443468c4507020c5444585fd0f6a30c466084b5020a005464b8ba709d201c45638147030210944d684c1033e066c19386c702a62a543f980350286054416c415380e6000c0de818109822df429082f7174e325c1d18215021e2aa46188b671982109c0138a990ac2327c17c83eb000e00f41ee808b165a05e40c385c482a30b8c029414595aa24042c58006827f008c00c80030cf606f462d8c590e761cfc006812d05b205444458a7d01a904de6228ab6823731140b640b5965a2c6409480b502d9023e5b3841b135a017c2d6819e8023134c004400d80e6247c00689190012000c5b38b2d001600446188c45135a1dd4640808f1a2233045d385530236000c5b38b2d07321a3208dcac708c203e40e681db04b20c9c009805d1566008c00c817b122d0046008807316910046554891f12320024269800316ce2e9c07d400d810e004400689188023023c00181c1026d003609f891f023600440068397081d04fe08d8073123e00243da8b2d174e000c5b38b4915520b0c58c8b05004e34440398cc1192e31145d3891f0012000c5b3811b16920b0c5548145165a0e640a38775186204a43bf817504b226b427484ef00e63304618849103b60c9c6228003010e023c2588917002606f422c84b9038e072208dc485123e046c04380ab027e245a08dc2c90f7e1ae205ec0091231023e05e8919188a30c4039800316ce08ec58c835706a2247c5d38d11198200243ba8b49165a051c55487b5160a05140948425135a2df40138153067a06d412c832702e2000c258891708b2046c48f823b09de090426081c7098e023a0b8ca990a32004c0398cc100b9054e5b381b7045e124208dc11b122d05064cb867a812b2d9c10c8095135a16cc2ef402d96fa00b2097c15305b904661bd8a7e81e7) (ReplayFast.packedGroup 6 0x114410a803108da0054640800300123444622816d192e15ac0ed8775087e05ac58d8c9f0032177a00ac10f002211042fe800f07b2005c6608015042a000c00487b516322d9c01a8b2d174e016400c806d152a006c554802f0175006e1cc868d158e118c5be81d308da06740c2833d03b6069a00bc01b002e000c00785fd123e246405782f100ce046402786dc8037000c48f80bf1231005e00a800f005e02a200ac01706c2003c2fe803909a212fc043891f071e00241be80af019a1f7c03a81cf009a1734085810d0bc604c434584dd066a005200bccc10072004410a800f16ce1104596839916320d5c3da85050d1a17f40058c4516fa247459484510b1e1d04008821516ce1104596839916320d5c3da85050d1a2df448e8b2900061dd464b80091552005c0088441165a006200bc03108c6017c0ba81db034d000e0048d11001e00445b38441165a0e6458c87b50d1a17f401a8ba700b2006448b8b7d03a62b1c2368463042a311455b805f067a000c554810f03b6037c061843f0036320400f8025003632041b080030bfa00d448b807f015e24641bd843d097e021c0618017123e003c04281af0072026406680730fbe0e3c3be806b0b9a203c098812b01720b3c16484bd050e244a012c003123200d448b843d0036320400880c3002e247c007808505960c1c05084bf1232115c1be8025031a024a00fccc1064e004c02e808b00720264066830b0196038c01e8a9503ca2a7439f8518803700445b38441165a0e6458c87b50d1a2e9c56385fd00b200d400c846303a611b46228ab700be0cf40048d1103b610fc19480c301be1dd464b80170006043c554891f001e24640428917042a2df42ef8c9f1636004c02e8401198221b4050843d06f602bc54e80ad152a1ad452a80cd007e0c3c29c803b0c561b4436481b104e20154312855503c203f40908595088a033c3d6810b021a034c064813502ce079c51d845d0106058200bc0470e060aa2001c4410bfa003c522874101ae00e42df800301be153c3d480568013029448c86fb0fd2222c1998c310012247c0088917042a2d9c2208b2d07322c641ab87b50a0a1a345be891d1652003c2fe80bf192e1dd45d3806f00b2311406e8ab9002e0c9c58d8cc1193e06ac640801f011e006a00ac4c9042500263ba8c970022245c10a8b6708822cb41cc8b1906ae1ed4282868d16fa247459485fd00b20064231800b08a211b400a8d27123e246462280bf00be05d413586c7028a004425f8087122e003c2fe800916921b3459e8361015e05da004c00f1232023c08786fb0fd2222c1998441165a004400c8b670bfa2c6402c8c45156e2e9c48b821516fa1ed401a891f1552006c660806d00ba2a54004402585e201fc164401f801e246400884bf010e17f45a486cd0a4e2cf41b082f1013605da00dc91f1232115c00884bf122e008c01a80a105e202bc21e837d00fe050404982c90ae2013c14881190b6e01f400f803b016500566938441165a00445b3800b07322c641ab87b50a0a1a3448b821516fa247459484510bfa320400a814500b211b406881bb03b61b1a00ac015123100663da8b67174e01bc01340159902247c48b84410bfa1ed458c801116ce2cb405f8c97174e01bc02c80270bbe327c021801116ce11043da8b2d006a003c0378ba7004e245c01185fd0fd202b40628a85013a009462280610486006c00c873f1476052c00a401b98622a62007c4410f6a00445b38b2d07322c641ab85050d1a06540a4808d0b42043c48b8597152a2aa45be84cb08c6002c228846d174e08540ce8185067a247c00d81db001e330419386c71a4e05145d384410f6a2df40088b670b422aa458c810f165a165c54a8917042a0674265891f001e3304004805c8037029400d85a30b4a010406182d701a9006e5d38441165a00445b3800b07322c641ab87b50a0a1a340ca814908a2023423685a10b2e03c42318137030a0cf40ed891f001e33040d34011806a110459689190056006c0b4811f029a03ac5d3885b152a059c48b819706e626d40d6868d158e004448c802b123e05a448b8775174e1104596811f152a0dcc3468ac7192e216c0a68167136a115c2958115032e06b4075801b0042110c04a858f188a2aa40168b1502ea01e405885a50b4602f40d381db01a23204051831902ad00460eb802902b2048c533846d00a2118c09b819b036e0042051c4430cd602fc26e80370b0201244cb8239048a0dfc1bb81df12e605fc051820481d7247c660800f00f1019e05784bf017e10f41bd8067059d004600881a68137252c56781bf064500560df869e801b07ec59683730d1a2df400685d7135a2ca404d8015064e1b1c0a240818102254404f81bf02b903a636e85b900f60494164403f8d6a17f434e4003800600fa04cc0030131039600181a281c7000c0dc40df8006141a065c0030195029e00180a68167000c059402f800600ba06dc00303e1035e001812681ab000c27b40cf80060972066c003022d031e0018108818b000c08340c38006056a060c003020102f600183ec816f000c12a406d800601b205ac003023902b600180fe8153000c07b40a58006143204ec00301dd025600180ec8123000c1928920811f000c074408b8006039203ec00301c501e6001815480e7000c06f407180061c2a032c0030dcd)) (q (ReplayFast.packedGroup 4 0x1fa41678037000e0074000807b0156285c51f818b0181000648f89190006245c1d387bf009203840008069022611f2003c0350022000c48b80090982246448f80050fd21ed4693813304b608542208b2d16ce0e640b2838f188a110c0108199001625d4032809f0112031c3c787dd0ada168454a82eb1552001c0f481d1162a11442c78c3103360032007c91f0006008401a82ec801304cc11d895101b206fc4ba4005922e246400280110006247c1d38035010a0adc15887bf0b4a168c36e8041031e130c07282a9016d00160088003122e0204099825b190208542208b2d16ce0e640b28b7d1232247c22b8c45033217f414f8097174e2b1c07d814702da06ec00285970b4216942d18a951552010408780090a6a13044cc85df0a3a0c9c363891f0006066401a8c3115321e6c009802301ca01f405b40058006247c0108035001e247c0088003122e0e3c099823b088600d40318005014e0054107839d0a7e036c2618076802b004400189170102247c1d3891908ae0e3c01080350fd2016c048808b02ba0c54234844b025d003e3f480910169002648f8457071e000c2218011006a03a409e83f7051a0fbc42d807101ce0e72001c9170fd2003c2fe80030d9a167c022871b00761a62001c441165a00445b3800b07321ed43468aa90252) (ReplayFast.packedGroup 3 0x48c8011000608ec01a891f122e0e9c00280bf000e000404282b1066e1efc05886dd00f6062c51d4001923e00440018919122e001400080070eea325c05f813304b632041d38441165a2d9c1cc816508ae0e3c622823b0042066401a85fd174e025c56380fb028e05b45ad81db034e008c019882900a6044c00483bb040a1fa4146800f13fe1f7436e82c9070228ec055804a801300d404f87e913fd001e22b82b7053d00060028917123e0e3c48c8003088600d400089b510b6057c07380230cb9000601a80110006245c0048919123e001405f823b0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008a060000840a00000000000000000a00040100004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008a060000840a00000000000000000a00040100004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008a060000840a00000000000000000a00040100004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 76, 86, 101, 103, 173, 175, 182, 187, 205, 206, 213, 215, 219, 234, 250] 0x400040008a060000840a00000000000000000a00040100004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
