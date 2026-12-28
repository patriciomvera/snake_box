import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19222443885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1c43786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x202304588a1)) (.fork (leaf 0x1c619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16e25c43817) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc34859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5b036)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1be1842f857) (leaf 0xb0559232))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a625c4a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232462849)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1141df)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c648a9)) (.fork (leaf 0x19a2744688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e238468851)) (.fork (leaf 0xe21bc34851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16a2b452885) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ca32462885)) (.fork (leaf 0xee1a433863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1201c02803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16a25449885) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1e43b837) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1da334658c5)) (.fork (leaf 0xe21b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234450861)) (.fork (leaf 0x14624c42883) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2b3)) (leaf 0x1722dc54899)) (.fork (leaf 0xfa1842e85b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1a233464851)) (.fork (leaf 0xfe1c43784f) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1181fb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xd219431845) (leaf 0xbe57523a))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23b4688b1)) (.fork (leaf 0x14226444819) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf3)) (.fork (leaf 0x1622bc5388f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc2f857) (leaf 0x11a884))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746c861)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x14226410819)) (.fork (leaf 0x1722d452835) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23c4748a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21a428831) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744d81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3846f8db)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb21240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x118a2f)) (.fork (leaf 0x1c218428821) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1aa2744a885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3344684d)) (.fork (leaf 0x1da1f43886d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xc216428849)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1578fe)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb614c2581b) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1922a444885) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1c437867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15229451885) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1c619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc58871)) (.fork (leaf 0x1b22644b819) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f21e43a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1be1fc3085f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23dc74879)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1322540c815)) (.fork (leaf 0x16a2cc52835) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f22e454899)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a27446885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ca2d452885) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xde19c31827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d43685d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11221404805)) (.fork (leaf 0x1e2304588a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c21842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2644a885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ca38c51863)) (.fork (leaf 0x3105209411822042804) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1c43782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xc057923a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c21842f85d) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225449885) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c64899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a444829) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c23045089f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1c236468861)) (.fork (leaf 0x14621c42883) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1c628c31823)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a454869)) (.fork (leaf 0x1a22444788d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16e2a453887) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xb215429845) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc50841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11c888))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10c177) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762ac4582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1da394718a5)) (.fork (leaf 0x18e23c44887) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe21b42884d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf617c2d853) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15226444885) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x20230458841)) (.fork (leaf 0x1c619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1422644b895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f21e43b859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x60040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d22a4538a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2cc49833) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1842e81d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc28831) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ca2b452885) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1aa33462885)) (.fork (leaf 0xee1bc33863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x3205404805)) (.fork (leaf 0x1822c456831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x11b886))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0599244))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce39471863)) (.fork (leaf 0x14621441803) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2b7)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623c4688b) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c234466891)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xea1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1b226444819) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2e851) (leaf 0xb4561234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1d22e4588a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c237468861)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc21741081d)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae32463847)) (.fork (leaf 0xf21a433849) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1f23644c859)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1c43684d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042882) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x158880)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x19231444885))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1922a448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x10f1fb)) (.fork (leaf 0x15a29451885) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1b22644a819) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1f21e434859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a424829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc6c879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1c237c68861)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225c0c817)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a2344280d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c436851) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1161a5) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x9a11406805)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1101bf)) (.fork (leaf 0x1c21842c851) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1c43684d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c230450891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105209411021441004) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xa213424845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2bf)) (leaf 0x1722d454899)) (.fork (leaf 0xc21742a81d) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a23445885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c234464851)) (.fork (leaf 0xe21bc36869) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2a452825) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a26c4981b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2c821) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a25449885) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1e43b867) (leaf 0x12781e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d63346584b)) (.fork (leaf 0xd618c2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e45c879)) (.fork (leaf 0x1822844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c236450861)) (.fork (leaf 0x14622c42883) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe21a418829)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe1842f857) (leaf 0x119802))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1622844888f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e2a453827) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21a432829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1181f7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e4588a1)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x114a27)) (.fork (leaf 0x16e25c49817) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc3a859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x42004)) (.fork (leaf 0x1da2c4568ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea394718a5)) (.fork (leaf 0x18e23c43883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x15687c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1822c450841)) (.fork (leaf 0x1c61ac32863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1f21e43b869) (leaf 0x129822))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe1842f84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x12681c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1622a4538a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1ba2744681d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xba15429815) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1822e454899)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc34831) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19231442845)) (.fork (leaf 0xd219c31827) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214424811) (leaf 0x10a20c02803)) (.fork (leaf 0x1e2304588ad) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c21842f821) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a2644a885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23645c879)) (.fork (leaf 0x1822844e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621441803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe21b41882d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1c43782f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15a2a452885) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219431825) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22844c819) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7f07e)) (.fork (leaf 0x17e2c45788f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2e859) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622a452829) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3182b) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d474879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1c2374688a1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51827) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ae32463887)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1131ed)) (.fork (leaf 0x13a25442815) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0x105177) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d62b45582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc528a3) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe21a428849)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x18c7112ae)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2981b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c718c7)) (.fork (leaf 0x15222442809) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1c61ac31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b22844c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43a859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x64048)) (.fork (leaf 0x15a2944682d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6c861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x17e2ec598ab)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a27446885) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21b434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19a31442845)) (.fork (leaf 0xee19c31827) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a09406805)) (.fork (leaf 0x1822c454831) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc216428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x105133) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2644a885) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1822844c821) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411821441004) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2bd)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1842e855) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1962ac4788b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x108a0f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x19a32462885)) (.fork (leaf 0xca18c22825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc217c2c851) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x108175) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22c454829) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d63346588b)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e474879)) (.fork (leaf 0x1422744c891) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2023846c861)) (.fork (leaf 0x10e21441803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x15229c14827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14224447889) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a432849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1422744681d) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2cc51893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023045f841)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c629c51883) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x14e23c43883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2981b) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c718a7)) (.fork (leaf 0x19226444885) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x20230450841)) (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc68871)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d434859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x43)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe1842f81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a62cc4a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229c52829) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a624c29813)) (.fork (leaf 0x1762cc51893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23045c899)) (.fork (leaf 0x1ba1f43085d) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c437851) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29442825) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ca33462885)) (.fork (leaf 0xde19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17626c4981b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe218428811) (leaf 0x9211404805)) (.fork (leaf 0x1822c454891) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842e851) (leaf 0xb7567236))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x2023fc788c1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1c436865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1d639471863)) (.fork (leaf 0x12a22442883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x2b9)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15623c45883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466851)) (.fork (leaf 0x1de1c43784f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2a452825) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1aa334648c5)) (.fork (leaf 0xea19431845) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xc217c2e821) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19214424809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844f899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1c2364688a1)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d452835) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a464869)) (.fork (leaf 0x1622444788d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ce32463847)) (.fork (leaf 0xf21a433829) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023045f8a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0x11c808))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108177) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1c43682d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1da394718c5)) (.fork (leaf 0x12e23c44887) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc21742884d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x18ff182b0)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xc21742d84d) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1922a44c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464891)) (.fork (leaf 0x1de1c437867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10ca17) (leaf 0x110a1f)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xea1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23b474871)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x73)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1a626c49883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1c23746c8a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc216410819)) (.fork (leaf 0x1ea2d459835) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 63 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19a2b446885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c436831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x19e32463847)) (.fork (leaf 0xf21c434867) (leaf 0xc458123c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1171bf)) (.fork (leaf 0x1c21842c821) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b45686d)) (.fork (leaf 0x16a2744a885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c859)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1c43682d) (leaf 0xd259d244))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c629c528a3) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d638c51863)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x19231c24847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e234464851)) (.fork (leaf 0xe21bc36851) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ca2a452885) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1aa32462885)) (.fork (leaf 0xde1a433863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c28821) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1e43b857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e891) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x20238468861)) (.fork (leaf 0x11621441803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15a2ac1682b)) (.fork (leaf 0x17e2dc59897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x119882))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x340580a012223044010) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1ce2a453887) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b2344648c7)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a2544681d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e450841)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1622b45582d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1da1f43682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18e29c47887) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91611f82459a82091607a82459a42091669f82459a560916654824599760916665824599b6091667882459a160916675824599da0916671824599b20916664824599720916653824599421aca07ac02901eb08ec07ac20b01eb08f407ac24101eb08fc07ac24301eb009407ac0f5048b04c4122ccef048b31fc122cd09048b3254122cd23048b32a4122cd05048b32ec122cceb048b332c66d4029805209161218cdc805300a4122c23f199900a61208029805232f2120c23d04830914656423d847a09061058c96847b08ec11ec241190908ee104823b847a31aa104cc6304130824632413182623442009c0130477090c11dc23f047700a411dc2450477082c11dc2410477349411dcd270477344411dc0250477342411dc0f5047733bc11dccdd0477333411dccbd047732b411dcc970477320c098cc7702632ecc63c40f59a2203d667080f59792338a012cd11004b33dc012cbcd19f1004e0098025848a009601480258486009611f80258416009611e80259a1a0096687802599ee009667c80258262009664b8025995a009665e8025999a009666e802599de0096678802599c2009666d80259996009665d80259952009664a8025804a03d663580f598fe03d607a8c76804b318c012c02518c904c61208131847a04c66418131990a04c663c813198d604c60988c64802708ec009c243002708fc009c02900270914009c20b00270904009c23d002708e4009ccf3002733d4009cce100273374009cccd002732f4009ccab002732b4009cc9f0027325c009cc8300273214009cc77002731b4009c013048f313c62a4245841609161228c9884173234105c20b191d08ee121823b8476337a121ccd10487000c669423b847e08ee11d8cce847f330411fc20d198508ee014823b847632fa014c24900530914014ccaf005332c4014cc9f00533264014cc8d005300a4647423b847608fe1248cb2847708fc11dc23b193908fe121823f847e322a121c2470487090c63a42478496091e1238c6084974074125d01b1899092611d8249848a326a11dc23f047708ec644423f848608fe11f8c728487091c121c24318bd091e80d8247a032312a122c23b048b0904643423b847e08ee11d8c70847f090c11fc23f18b9090e80c8243a02e3122120c23b048308f4637423b847e08ee11d8c5a847f405c11fd015188d08f611d823d8472316211dd0150477404c6224239a02608e68088c42846f3fac11bcb8f1fd1002e0058ed4846b002c769423380163b42118c00b1d9d08be0058ecc845b3b2c005cb871d910026004800b980e002a115c0090457301400540078012001e601800a800b0014003cbff000d08a6002822997fa001a113c005044f2fec0034219801208665ec800a80070014001cbc7000d000600080039782000a108c00104232efc001420f8002083e5de8002841b0004106cbbb0005082e000820b976a000a104c00104132ebc00141ff972207fe5c48b9e83fb2e3c0fecb87173907ee5c481fb97222e6a0fccb8703f32e3c5cc41f79496002a0f9ca41001507c651e800a83c328ec00541dd9422002a0ebca0f00150756506800a83a7281c00541d1940a002a0e6ca030015072e4fc800a838327dc00541a993e2002a0cec00b033b27bc0044199801606664f58008832f002c0cbc9e70011064e005819393ca00220c5c989000d06264c18006830f2604003418592fa001a0c1c94b000d06064a4800682ff251c003417d928a001a0bdc941000d059649a800682bb24c4003415b925e001a0acc00702b3249c0024157800e055e492800482ab1e6400141538e02002a0a8c6fd0015053e37d800a829b1be400541498dee002a0a3c6f500150516377800a82871b4c00141418ca6001a09fc651000d04ee32780068273193400341378c8e001a09ac643000d04ce3208006826317dc001412f89ba0022094c4db0011049e26c80088247135c004412189aa002208ec4d30011046e26880088233133c004411789560022088c4a9001103c6252800881df128c00440df893e002206ac4990011034e24b800881a3124c00440cf89220022063c48f0011030e00480c38916002a060c0090183122400540bd801202f6243800a8177002405dc483001502e600480b98902002a05bc40b000902ce20380048163101400240af88060012056c401000902ae1ff800481530ff400240a787ae0012052c3d30009028e1e8800481430f34002409d8786001204dc3c1000902661df8004812f001404bc3b5000d025600280958766001a049c00501270ec40034091800a02461d78006811f0014047c3ad000d0236002808d8756001a045c387000102261c18000810f08d40004085845e0002041c22d00010206115800080ff06240044077830e0022038c185001101b60c1800880d30604004406582fe0022031c15b000101860ab800080bf0544000405d815e001202dc0ab00090166053800480af02840024055813a0002029c0990001013e04a8000808b0004022c093000500f6000803d8122000a01ac001006b023c0014033800200ce046800280630004018c08b000500be000802f8112000a016c001005b021c001402b80c20002014c05d0001009e02d8000804b00cc000402380620002010c02f000100760158000803700a40004017804e000200ac0250001) (ReplayFast.packedGroup 6 0x2e04008c3c900231ec4008c01102fd07265c981c9969e072621c81c9874211d20bfcb9302ff2d6c0bfcb8102ff2ab40bfc1fb02ff05ec0bfcaf102ff07340bfc1d302ff060c5a7417b972605ee5c0817b82fe05ee0bd81c98ff607260ea8b4e80230ef4008cb9300230f14008c1ff00232e04008caad002300440e4c73b0ff500465c08011972600461e0801195ea00461de8011878a00460ff8011879200463d980118f620046115801195f2004657b801196b6004655680118fc6004600881c9943e2bc20e3c11d038f049c29e4011972600465c08011955a00466008011875e00464b0801192c600465c5801182ee0046026801182160046084801180ae0046127801181da0046073801184f6004613f801183b600462c78011858600462bb80118022071e0e481c7838e0f2e03683cb85aa0f2e05683cb816611e21e4cb9307932e041e4caad07931cec40043c597260f165c083c5955a0d2a1e0c3bd07832e4c1e0cb5b07832e041e0caad07832d541e0cb8d07830f041e2c34b03fd0f0e23c83c397ee11d21e0ca77078329ec1e0c4c5077f14f41dfcbf90a6d04ce09987da877b2e4c1decb5b077b2e041decaad077b2bcc1decb55077b29d41dec1e1077b29e41dec4c5077b14f41dec4ef1665060e5c081839002060e3fd81838f62060e0c181fa8777015c12743b397260ece5ad83b397020ece55683b395d60ece57683b387660eee5c983bb96b60eee5c083bb955a0eee5aa83bb985e0eee5c583bb94720eee1db83b0877326c40fd43b794ea0ede53c83b5874214da1d9cb8107672ab41d9cb5b07672bb41d9caf307630d2c1d8ca1f03fd0ebe5c083af92ce0ebe4ad83af83f60ebe3d883af8cf21ffa1d6c34b07571cec0ff43a78cfa1ffa1d2c1fb074b26c41d2caf516a50e5650f8395945607fa1c3c81b070f20241c3cb85070f0b7c5c0438585be0e1617d82ba870713bc29a4381956e0e06557838197020e062b68b9286ff02fc1404375898a0dd626383758c1e1d721b7c41f17190db601f8369818a04220d3c1a704350d9e2cb836796122e4a1b2c22306c707941b0c1ed03f90d7e5c9835f95e60d7e5af835f96aa0d7e0f08b3286bb25bc1aec96d06bb25a41aec10906bb01345c5435980fa2e321aac5d317250d463bd835183d20d460ff8351845607f21a7c3e7069f0f740fc434d8ba22e4a1a5cb8106971cc41a5c7af100105b65c2816d82da22220b9c16f02e705cc1a4c88917090d16807901e800300047a5434380023d221a0c0011e8d0cfe0008f4481eb03d470a433d81ea384a19dc0f51c210cde07a8e0e866b03d4706433381ea382a009c0131b4509161228d8e866309146c6432f848a362a196c2451b110c6e1228d86841f083c6b44317841e359a189c20f1ac90c461078d62861f083c6b040298052355a186c0291aa909061208d388613090469b423d847a340a181c23d1a01098e1318ce685ff098c67242438486335a17ec24319a908fe11f8cc685d308fc662423b847632da124c24919490b4e1248ca28417082c64942d184163242104c20918d10b3e1048c66847308e462b42cd84723152163d01118810b165c88aba85872e3c2b84269971e09a215fc51f057f170423e42bb91222e1215bc7ad056f1ee4155c2b317010aa61d082a989de14d2153c2df05650a8e40d8aec853f2084572429b955a2b9a14cc73305331d040ff429797160a5e194829787220d6a149c9a116550a4657b8b2e8507038c141c03b0229099e28382678a1e07f2108c0bf050d00067a0800180023d0a07ace0701eb08447044029848200a669e8029805203d2127c0eb049f03b4127cb81049f07e4127c683049f089c0fd4241847a0906120824e80530904014c0291a1508f6131823d847a33a2120c23d04830904676426399c2098e67180c98ce603260648b7c849f341c127cd1d049f347c127c0251a0108f611e824f8486336211ec23d049f08fc664423d847608f611e8cb88477092411dc23b194d092664f8249994201ee316807b80f62df2009c2450027004c6c842459b06091610c8d848027004c122c029048b0904122cd7f048b35b4122c24d048b0914124cd2104933424124cd0b049333dc124cceb049303cc6704245841e091600982458476091611e8245847e09161208245848609166bf8245849a09166c082459ad2091612582459aaa091669d8245848a0926653824999720926124824f9992093e66c8cec849b35bc126cd6d049b2f44688424b9ade092e6b6824b9a862f5a124c23b049308f4124c23f0493090c124cd6f049334ec124cd3d049334ac124cd1d0493341c124c2450493329c124ccb904933324124ccd9049333a4124cce30d55091669582459ade091665086ac8027083c009c0131ad5083e6ae820f841e357a009c013048b0904122c029048b3564122cd5b048b350c122c245049333ac124cd0b049303d4124cd3b048f34a4123cbd31a5503d607a8d20848b350c122cce1048b2f2c6714029848200a60148cf084830904122c24319b509061208245847e332a120c23d0483090465d40138476004a11ec23b047b08f4654423b847609161058c94847708ec122c209048b08e4122cc7f048b3204122cc77048b31e4122cc69048b3154122cc4f048b2ea462840138026091611e82458482091601482458486)) (q (ReplayFast.packedGroup 6 0x36942a0c73d1b4d139e27382228997132c2a0ca37171514ce1f88533809a0422298c5e916f914be172852f85be14be173852f972614be5c0852d955a14a2295c20b049114a65aa8b928a4f0fbc239452584a2131a291c2510515084e10985388a3f19e428fc67b03f51476277821e8a371dec28dc1ef1705135e5a88b92860b0c1426b45198e261466304875c8a2b14e428ac5350a2b0484287c0df03f913e62a28b3089eb2e3427ac37b09eb2eb41be44e79756087a26eca3909bb28c429e44db90ae136e42f84db9706136e1288b8086eb10d41bac43d03f105c64488171912a05c60b8832285af02d414341b9898606e61ba8b8a823f047c0dcc12503f101765c1805d85ae017602e82da835f06e40d7c1af03f913661288288860b0bec182c85917050bce1798305860a13665c284d790c22e02232c8ad08cb22cc23244d5970a13560b7831889a72dcc269ca5f1655134620784d1886a11f2267c12b099f0f940fc44c7832a0a2a0d9c1b3098f06dc5ca44ab90ae223a254cb7d095317cc254cc0d0bd50ace5c082b384ca0aca253c92106ef0ddc5c641c5838a07f2252caf9094b16845c944a395e6128e5278b32894328c4250c38115d9127e3708478893b183c3af437986f22e3224dc3810937158457644999702126615884998f7212661328b82890f25cc24342b185622e0224bc85f092f215c24bcb81092f2e0c24bc2650561125616c8b828927067c249c1a309272df4248c6050eb9123e5c9848f96ca123e556848f90be2d52246cb8d091b0e44245c32906ed12263658489981e1b22243ca2f15c91216279821a89072e04241c7ad09072194400448185d6120616f848185da12065c984819706120657b8b5488e32e4c238caf708e3215c238cb5f16a90d6e1ad8b8a88df0b94191446d94ee11b653a81fe855f0abc5c0446b94f211ae53d81fe88cb1a64232c69f172d0eae39883aa88bb1e7c18c445b872614d222cc4ef0a690eb65c083ad875a2002229c4ef04350fee4b983fb87f62e2a156c2ad17010a6e5b1829a886310c47b7442b88563ef2228c4311ee1113e2188f72889b10ac7df4449931e112635086c888633dac218c2291ed910ae7dc842b84563eea1c3c76f070d10a621a8429882211e21e0c3c11f05109e1e08f8488470f047c344159f2610562248f9488273f64209c5151fb5102e5b78ae4881314d4204c5390813031c200440788360f1a202c381080b2ab4202c3d91725100e003849c88031424200c50103f90ffe42b889087fb21245c143f38cbe0fce33a81fa856b0ad45c043e78a8a0a021ecc22907b10ec65c983b18b9a0ec61d883e78a1207f2135c57504d50f9635183e5825a2e0a1f0cb8507c31b7444443d9887a0f621eecb8507bb1b841eecb7911110f6e1f583db87c207e21ebc3f117150f561f483d587be07e21e9cb8507a72d941e8c85f11210f3e5b78ae484d32e0c134cb8104d31f0413441bf8e7a06fe0df8b80879b1b7444443cb83da0f2e272821c879326341e4c99903f50f16128828a87833dfc1e0c0051f010eee3848766876f1ba41dbc82311110d463bb8350876b0bac19143b3970a0ece0bb8318823304641d9c1270445046e08d83b38252088a1d8c5cd076304842e843af84a20a3200ccb7d0033031400cc19f00310e965a98b92870f1dac0ff434b92da02720e4c07516f904ce574813398762b9204ec971013b25d404ecb8b013b0e84239405780ae02760bd809d813a11ca008c2e500230b7c008c2e700230e1c008c011026728ac0994183822207f2099c17702672e4c099cb8102672ab4099cb5b02672bb4099caf102673004099c71b026704cc0c1c17f03070d2c0c1c35f03072e2c0c1c3a10307130c0c1c473030707240c1c18317190d2e5c9834b95ea0d2e1a583a596a60e964db847486bf258c1afc95703f50d2e5c9834b95ea0d2e5a9834b936e0d2e23c834b97ee2e320e4ca590393299c29a41838846060e20f8b2a8087010c0c1c60b16f905fe4aa81c882f711d40bdc47302f702940bdc0a903f104ce5c081338f6204ce09987fe80230e1c008c2e700230b7c008c2e500232e4c008cb5b00232e04008caad00230b84008c3b3002300440bdc17b02ff30240bfca3502ff0ec40bfcb8b02ff2bcc0bfc3b716a905ee5c9817b970205ee556817b869605ee5ad817b95e205ee0bd817f83fe05fe5c9817f96b605fe5c0817f955a05fe579817f96aa05fe0f0817f96a605fe600817f939605fe0bb817f863205fe1af817f966e05fe213817f88e605fe1cb8b8c82f72e4c0bdcb5b02f72e040bdcaad02f72bc40bdcc0102f71cec0bdc17b02ff20040bfc7b102ff060c0bfca7702ff29ec0bfc1c902ff0e940bfcb8b02ff0ebc0bfc96302fd0ebe0bb83af97260ebe57a83af96a60ebe4db83af88ea0ebe1cb8b8c874b130c1da41c9972607265ad81c992c20e920c1cb8103072e4c0c1caad03071cec0c1c80103071ec40c1c7fb03072d6c0c1caf1030730040c1cb4f03072d540c1c1870307060c0e4c3af0393056c0e4c9610393258c0e4cb8b039305dc0e4c3190393130c0e4c1c907770ef41ddc7a907771d7c1ddc051077704241ddc3bb02150ef61d083bd8a6a0ef623983bd8b5e0ef659581cd89ea2e32008c4c500230ef4008cb9300230f04008caf500230f14008c1ff0023) (ReplayFast.packedGroup 6 0xc3a11dc23b04c508fe11f82fe847708ec121423f859e0bf211dc23b047d0b3e17482cf996a0b3e16982cf98f60b42163c2cf058f0b1c62944a5894a15ea2eec07d0bb905c60b883208be30a542f843bb809a0eea333c4ed0ccd072638881c8891b199424645e98cca17a2173c2e505cd17de52f85f68927065424946d189562e1224bc305092d0ede1db8b84880f089c20346cf91222e12206c00508190b7616e8b828b9b17345c946b3909a2e0a358c88f17091aae4498b848d5322345c246a791162e1234fc84717051a665a78b928d2b1fec5c0468b90962e0a343c80317011a164008b8085870e04161465580061952127c0db049d173e2e78b9285ab0b545c145d58baa2e4a340c8cd171517ae0038a00858b17ac5be420d87020b1204fc20d013d0c861908b8486330c645c2431f863e2e122f9c5f316f90dee1bd8b8c878f089c1e3437d86fa2e3233fc8c5171519ee4618b8a8cf326841a8c6e10d95095e0fa8350829b095c0a6c7c1170105265c18149829205360a6884a8cef067c10d4673843e19ce10d867383da19ce0f2867381a207f2336c393171519a65c2866996f2197a333c41f0b61197e5c2865f8dc2223a32dc3970a69196606d8659816a043a32bc0c50caf01040844367894a0d9e1b38b828ca728b4329ca2103fd194606c865181d207e2327c227127d12b616f84ad85d612b65c184ad95ee2e4a0c2c6c5030b1b340c2c15b030b06142e3422b845612b2149cb710525193620f864b872e11ca104c20918f9192670b8e1a8c8f385c70e46459c2e387a321ce6b1cdd19067358e708c7f39ac736463d9d263a5a31dce931d3118e67498e948b4b169475346378b4a3aa231ac5a51d4916862d08f648b2f165c7c645858b0a3ed22c0c5811f8915f62be8fcc8c67385c71046319c2e388a317ce6b1ce518b67358e748c5739ac73b46279d263a6a312ce931d39188e7498e9e8c431694755461f8b4a3ab230ec5a11ecd186e2d08f688c33165c7c746178b2e3e4230ac5851f6d18462c08fc68c1b15f47e7460b9c2e3892301c5a51d5d15e62bc9000805300a46d046019fde3fc22bbc5771fed004e0098dba833706340cdc19b03f917fe1cb847e871714d41c5c53d07170e2c2ffc087172917f60f585fd80ce08921ddc041077701441ddc3bb16f917ee4b685fb902a2baa2fcc07d171917de53085f786b2086a2fac07d0beb13f410d45f1970617c607485f1853a0b6608f82d88bdf151457245ed87ce2b922f4c0c90bd319bc2f4c1090bd300fc5be41a78e32069e38881a796fa069e03a81a68bcf1c645be41c98e3a072638c81c98392114a0a2c75f028b05143ae45e5946217863d4875c8bbf2ab4576448d81921236331848d891a0a022eec07b0bbb174c2eec6cd0bbb26542e3451f932a147a2edcaed0bb72ab45c945d9875617660ff85d98e121d822e9c07b0ba701f436241d583aa07fa2e8c0cb03f10a9e1538b808b8f04fc0fd45bd85be0c822ddca310b7728e429a45b980ee0a320b0c1610b73043c2dcc06106450b9e16f82e785ce16e65c985b9970216e65568b528b6f05dc23945b58d420ff22d9cb930b6716545c145a782d2087605f810880ff1a6c03fc6a103f5007e0c8801f843a007e03f801e861b0964186448d833e2df2186c18f05110bb62f68b7c859b12345be424d85da09364348b8084972e04125c1ff04970eac125c7c31001092638b82498e220a02122c5930ba108e637082398dca0c62107c3f10211082e128820b84ba082e5c0820b9026082e556820b87562002098c28102630a24098c0b50263136c07dc375172500960128d188027004c014c245005304c4014c23d0053098c014c243005308fc014c23b00530924014c20b00530824014cc7d005331dc014c02901f735ec07dcd6d01f70c0c07dc0fb19ed04c6098820f8482083e014820f9af6083e1268d18826300a4098cd7d02630c5c098cd7b0263092c6a8402582620096012820f8606346a098c131041f0824107cc7d041f082c107c249041f08ec107c23f041f090c107c263041f009467e42098412083e11c820f858e083e61f820f987a083e166820f989e083e5d18c508053083c014c029061b0c24186cd2b061b34a4186c30d0b4f350c5e945a58b4a169e5c185a78b4e16ce5c285b39d4616ce1738ea08b4b16942d9cb930b673a8c2d9c8671d41169e75185a7860a3a822d2cea30b4b0bcc75045a19ec216861138f628b2f3e2c2cbc9af1f1116167d88585800e3eca2c0cfc30b03132c7e0457d9f9215f60048fca8af33ff42bccfff0af315e42bdcb01170515e67ff8579894a3ff22bbcff30aef0e047fa457184a20a1a28cca350a3112ce0fe84b3880212ce25985368adf209c26a456d8cb207ea2b3c40106a9143e29a850f8446143e29c850f81a2143e0c7850e8ab702cc0fc41bd870206f6556834c836b06f40dac1b51729155606e855581c62e5222ec45d0aa91566388875c8aab1e7c5c241b98e2206e22a7c7ff170109963d9826584ca2e02247d00920150c765c9831d891e0c76296831d970a0c76434831c85b70b6c5c141b18f6e06c63d881b18a9e2e020d6c1b1035b06b45ca454f9706153e17c854f84ca0b6a1cdc39b171915360ca82228a8f13bc111452d8a5a2e4a06fc53901bf037c29a4543844a150e5dc82228a83))) (q (q (ReplayFast.packedGroup 6 0x1a5409cc1390d090d865c1836185120d8616d8361831e0d860d083608e833b5c3a0c32b1db11cfe6eb873f83de375239dca350dd51ce60628b7c856f2e1415bc17706310ace15b82b385662e0a39bc8570e6f136c39bcb830e6f0bec1554735864e100a397c77b0e5f1ddc0ff472d8c0a1cb6307872d96fa1cb62458b8a8e570c941e3448b971a122e1c9848a8e4b12c4392c3930a7512665c9849985e6173224bc499092f125c391c2f317251c7603f86cc8e2f3f6c38bc2671fb106ee6d381bb8376369238ac06717290ee64d983b88e1f06fc0e2446b843211aa382c18f0e0b1c14386c0f103f91bee0c786fb83421bee28a86fa8e1728d4385c6eb0b751c160c7870583060aaa381c0fd0561122e5c6848b80f2122a380c2b10e03045c15a448b89162e3237fcaad0a9d1bf61d5875e8df70e5c5c646f980e2060a2d2c07b0b491bde5c186f784ae1a7a37ac253051519ae12982888adb19ac2b646f3895e1bce25c81fc8de316cc5c046ef9f261bbe36c8f948ddb01f45c64529832a086a0e8cae503a30744575446d83fe11b623685288dd70e845c54529955214a236cc9b90db11b9e05382b4836b18142f241ad835a06d60da81fc8dcb2aa4372ca1d15cd1b664db81fa889702c40fc4445888a112e2258b948da73bec369cef70da71b4c36c46df942e1b6e5548aec8db33c3c36ccf0b0db33c9436ccf210db318c431fc62f0c7f3d5431fcf530c7f1b6431fc63d0c7f3e9431b45b390a216ce42f85b28c071644301c5990b7b2e4c2dec857170516963c5821a8a4f0e84293434f86ea0d3e1a78478838f071c2d2c4e1044516867828f1e86373b74776422d845a3bca187cedd1de508c61878230847f0c6c11f4597861e08fa2bbce3d0c050bfe71e82fe859f0b3c716432d865a376a2bacdc11bb514ae6e08de088a336646d542639b3236c2121c24304c5113e2d2822d845a08be117831b86360b462d082d18b2e0b462bb82d185a2113e2ba832d8a560c462288311889e0c46188832c813b25b404e4311847a0c4211dc5bd17090826104823a86070824181402584120092316c2090c7d1696104862c845b0824116422f841208ba18dc2090635168610485a48b2f08242d045778412165a168c20905a115d610485768a570824295445184121142227c209089d0cb6104832c86230824188423d841208f22b9c871157909062ba8572804b0094120463f804a34ca181c3030c7d08ee11d8d2e8c7f08ec69a423d847608f22bcc579200908de7f082368c733f7c31c442b88563f5a31bc6371fad108e211863e8c6b18d431f46d988463e7236bc6351f39000679580008c673cac31946d39e5218ca324ceff1e25191e77e8f128c573bfc78a400b80163b9a30cc62b1dcd0cee30c833a8c43186431046178c2e1882322ce371c99161671b8e4e81eb37b407a444d9bda1612009c0131ba50c5e0098dd086130c2418b42418482113211dc23b1a29190e803900a858f313c163464198a20b1a218cc4f086118ee6288430884f109c7ea43c1878218ea31fc3c11f3d18f61e08f98867b0cf47cb463b867a3e6a11dc23b19f9009611d80248af33fec2bc42379fce08da31ccfe5046d10ae7d5842a8c6f3ea421544239eb2108a31acf570845000679f80008c673cf400043439e760d0a318cf3906850d0679b83408c5f3cd41a0433f9e620cfa316c62d1ddd08b61168ede8c5b08b476d400b9d8e002a315cec5001508d676182348c4f3b0411a42339d7e08ca312cebd046508c675d82308c473ae4118422f8c4608ba11fceb5045d08b611f822c8c4708fc75b433b9d220cea310ce8f06750cde74683368c3f3a2c19b43359d120cd230ece8706690cce74283328c373a0c199431b8c360c6a187ce7f063508fe11f830e8c3708fc74046199cd218aa30bce670c551856732862c8c23398c316460d9cc218ba305ce5f0c5d180e72e86408c03396c32045a58b4a190a17fce570c8508fe11f82fe8b4b396411fc23f1c75168671f823f847e38aa2cbc23f1c5d03d670180f48b0b381407a42fd9c020bf22c0cdff05f90ba66fe82e88afb37ec17442d39bf20b4a2bdcdf705a50b462bd82d0859f37cc168423f847e0b3a2bdcdf5047f08fc6ec45779bba08fe11f8dbe8a57370c11fc23f1b5111466d6823f847e365a227c23f1b350cc66bc8330865f35dc197432d889e0cb2131cd73065908fe11f8262889f08fc6ba43179aa60c5a226cd51062d0c4e6a683128623113418842439a920c4211fc23f048511366a5823f847e34b211ec23f1a61009611e802486070c0c012423f9a2608fe11f8cfa841308242954345a01a0d12163cc3d058d10c661f82c6846f15dc11bc2370c0110ae215860c884f109c2be442b88561842213c4270b0110ae218844c884f109c21544319f5e1852213cfad0b09108e211861687830f0430c433d867a165a211c44f08450f062188426867b0cf41e0444f889e3df2218c4311ef50cf619e8f78889f168422744318af6114219ec33d086116867af861a8af73d7430e433d9eb61682116ceb304590cee3118602866f189430f43358c4e1882199c63b0c6d0c6e31e85a4861f18d4187ce7d0c710bfe72a863e81eb03d430542fd867a18c2174c33b0c650b4e19b864485a30cd432342cf8c920b3e6f8833284c735c418d42439a8e) (ReplayFast.packedGroup 6 0xbc600882f185ca0bc644e82f1831e0bc60d182f183420bc6178838b86460e2e16f838b97020e2e172838b97260e2e556838b904a0e2e3858af085e32e04178cb9305e32ab4178c52d05e30734178c3fb05e3043c178c10905e3010c178c01705e30bbc178c3ab05e306a4178c35905e32bb4178c21f05e32e34178c2b905e307b4178c1eb05e30a1c178c1fd05e31624178c0df05e30e741c542ef8e161d82126c2f3049907460e681d18fc607465be81d18646074618c81d1904a074605f81d1915a07461da81d185de074617881d1890607460e888b1900222c645788b1800e22c60d488b186b222c60e088b1843622c65c688b1831e22c620088b18a7222c61c988b1873e19ea457cb83115f2e04457cb31115f07c4457c3ab115f1fac457cac9115f22c41ca47eb87561fae57887eb8ec21fae55987ea83a320940e8c1d10e2b06a457241d19706074641281d1970207460e681d1817e074659881d183a21c56572871583e21c560ff8715946a1c5626e87158b761c561d5871584321c563de871597161c56288871587461c5620087158d0e1c563bb871583421c5607387158e2a086a241cb8109072e0c241c0bf09070fec241c1090907010c241c8b3090722bc241cb3109072b7c241cacd090707c4241c3ab09071d84241c483116b1a1445ac1a3116b053414548b3839a22ce00388b386b222ce10d88b3971a22ce0c788b3880222ce1cb8538915f2e04457cb83115f2cc4457c8af116707c4459cac711670e54459c3ab11631ef434248af966222be57688af83e222be55985d8915b2e0c456cb93115b2bdc59848ab972622ae5c188ab95ee2cc2454c32b1715229e20b88a7885a1942452c07d10292276145889d8572088a44dc75d1137072c2b9489984a60a12423c3fb108f25a423a44c18982211a44bc4e50f1707b410f44b7898212de25b878b8f16225e2608897896e0d923ddc5370f7714e43ddc4af0f75224e29c88918342223e0c78400911b0794446c18f044920864108764826b1b1409ac1350d91222e06f888b8a72222e25c881e900f063c40f474f80f219da386c5350e1b14dc386c4eb0e1b138438643ad900e0eb200fc01f16f919ae0c7866a84c32e0c130c2610e9d22261c9888989e614d222dc4c308b5220606b81f8829312b40a4c2df029121de7a7887787523d32438c057021511ae23582668fd310643f441d583aa2e32437c81310df2ab457844fb83da0b6a25fc4fb097d21b6775886d97de3ba2433ced710cf0ce476c486597ee11e2430c0b510c30a2c430c05b021d217603f86c68e73010c39cc6090e731ce4084485b85be0c7a240cd2b09031a8c6944269857209a20eac3910e6905260ea814982921206240885b83ba07fa39ac9af0e6b268423944bf897e1cd62a4873583421cd242cccf710b303ac67c485590022132429c03b10a70394085484d8e321d822f1c1eb0bc701ac10f44318862178e2f182c690973b5c425c8a31db1212651285eb914217aa423c4b703f921160ca8280907f15941584839943620e651381fe900f201c5c0483787562e02418c6571715208660987668cfb19f412747638ec62086610875c903f049c0fe481597a6052a404c76710131d74404ca270755200e3b38803984a1d82400c6091003010c400cb8b10030fe4084477b95fa1dee579877a8fff09ac3ffc7650fff162c3e141d5829207523fec71b0ffb1c1c0ff476d80961db22f3c0430bcf01042f3c5e70eb91fee03d86c48ff3194408747f1896214ea3c8c79109111fae38481fe8fb32e043ecc6510fb30ac43ecc56b03f11a9635287d88fd3103c0fc42d784aa0b5a296cb930a5b2bcc29647818f022e023f1c0750ced0a6614c87e380121c3a31fc30f0c7f3c3431fcf270c7f18c431fc31b0c7f3c2431fcf230c7d1f761fd87dd92c21f7608787dd83f61f7600286508e431c845be47d9899e1f6634e87d9845207ea3ebcab315d91f4e57287d398562bba3e8c4c908b51f3e44f864e8f9701ac3e5c07317291f1e57b8b328f8b3e4c3e2c9b51f291f0e38987c38e7209223e0c48916f91eee26f81fc8f6b03243dac0c50f6b1b143dac62916f91ece1fd87b387e21ece3cd8ae68f63133c24a47af95d61ebe6138aee8f5728d4336c66d0b751e961cb8b8c8f4329543d0ca6503fd1e6e51a8b8a849b09345c9472b87f62b922b9c8130ae70eac3b5436b9e320dae1b58f1687d70fac395420d90de08362b9820c8f3301ec3ccc07d0d8d1e5e32e87978ce207ea236c0a305610da65c9836987fa0da634f836982a211b2135c76b04d71d7c135cb7d04d7010c1b4424b9726092e5c0824b955a092e575824b95da092e0bf824b9392092e50f824b9456092e1d2824b95e6092a134c08304d301dc134c30704d309a4135c26b061504ee09d81fa8f2b2e143cac17706311e4e57b8b308f2325543c8c96100fd1e2e27281fc8f1319bc5be478583f61e1603f87858cba1b323c0c7c5074d1df62568b308ef72e4c3bdc2e517051de603d8779890a2e32285c50b0ef3140c0fe4777821e1dde5d881128eeb03143bac19f05151dce07982b08edf1a943b7c69d03f514b60f0852c8edb00ec5ca476b8eca1dae605875e80332df400cc04100330ca400cc07900311d565c1875584b21d3e0f282da8e8f293c3a3ca5907551d0e2798b8c8273)) (q (ReplayFast.packedGroup 6 0x724105ca6f04172e34105c39f04170c64105c3230417082c24ec4c5093b0e5c29a420b971a082e537820b9046082e3cf820b841612761cb849d8cda127629a849d97161276265849c873f07241cfc2ef073f29bc1cfcb8d073f0e7c333c52d0ccf0e5c333c5350ccf132c572456f87ee1caa1cfc96d073f25d439542ef85de0c8a1c5c42501390d660c7831d81be0c7640f853885df13dc177c2ef063b065418ec21b063b01f45c642ef86b20bbe5c082ef83920bbe27b82ef8fc60bbe5be82ef8ade0bbe33682ef97160bbe30382ef873e0bbe38582ef85de0c760e0831d90de0c7633d831d87162e4a177c4f705df1c2c177c35905df2e04177c1c905df1f8c177cb7d05df15bc177c66d05df2e2c177c60705df0c64177c82305df0e7c177c24d05df1a54177c88305df0bbc18ec2e5063b0c743f543598ade0d6627b8359895a0d6627c835986b2199e59886678436199e5c686678df6199a3d5c5390f571404287456f873e15be0e4856f8ade1eae27b87ab8e162b921cfc4f7073f07241cfc39f0f5719b43d5c97117151cae210864a8d2b124c34ac21b06b11a163268b8c8cdb130c2b6c3a10a690e7e1fb839f83920e7e1a5839f8ade0e7e4b6839f92e20e7e212839f97160e7e1d0839f8a5e0e7e29a839f88ea0e7e265839f8b920e7e2b6839f873e2e022b6cb930adb2ab4576439f895a2cc21c5c4f70717001c1c5c3590717086c1c5cb8d0717063c1c5c39f0717100429c42ef83920bbe05f82ef89ee0bbe38582ef8fc60bbe5be82ef8c0a0bbe5c082ef8ada0bbe1c582ef85de1faa2b6c6050adb2e0c2b6cb810adb22bc2b6c1cb0adb2bc42b6cb310adb1d842b6cab50adb2bfc2b6c7f50adb15b434b452f8a7214be5f9853c8a5b209c18c44ff8d3e13fe09f868a89e30864200442f829a10be3d6828a870f2e0c1c3c3870d150bc60ca85f683930724178c42f05e3297c178ca6f05e32e34178c2f109e31314278c3970a690bc605f82f183920bc621782f194be0bc65c682f189e20bc653782f18fa20bc65c582f185e213fe51a8ae489e30fec278c35d09e31084278c3970b6d13761fd810889072bb4241cc2f15d510be0e4842f832a10be27b842f84360d621cec783073b01f41cec8150d3d0bc64128318849303c4155420b94ca082e52a820b841620da0f0c82103c31d940f0cb8b03c3132c44441d183460a020e4c319039307440e4c1c903c320940f0c4f103c31c2c0f0ca6503c30c8c0f0c45d03c302fc0f0c1e104932e04124c2f1049317bc124c249073b1d941ceca5507550bc622e82f187f60bc613582f194aa0eaa0f0c45d03c302fc0f0c1e105e30fec178c5ef05e30924178c76504170934105ca550291078608781e18212078614781e180860786105875c839307440e4c319039320940e4c0bf039313fc0e4c7e303932df40e4c1c903c328c40f0c1e105e3072c178c4830bc9078605f81e183a207860e481e18632078619181e183c20bc651882f18f520bc627f82f18fc60bc65be82f1873a0bc62b98b8083c309340f0c1e105e307cc178c1f105e314bc178439d86320e760e8839d83920e76412839d94620e7627f839d8fc60e761ce8b7c839307440e4c0bf03930724177c32305df13fc177c35905df0bbc217c21f085f2e34217c2c1085f10bc0a542ef800e0bbe19182ef849a0bbe27f82ef963a0bbe1ac82ef88a60bbe10f82ef971a0bbe0c782ef885e0bbe40a82ef8d3e0bbe0fa82ef83fa0bbe1cb80de839307440e4c4ff03930724177ca3505df16ec177cb8b05df0e4c5c641c9817e072618c81c9904a07260e881c989fe07263f181c996fa072619181c985de072617281c9876a07265c081c98646072612681c9871607261d581c9839213763b084838086120e40084838e5604220e4c1c90907068c241c70909070f9c241c7d703fd0bbe19182ef849a0bbe27f82ef817e0bbe5c982ef85de120e51a848389ba120e2dd84839716120e04384838112120e3bb84838746120e0308483890614b65c0852d955a14b618e852d875614b61ca852d8d2a14b6342852d81ce14b63de852d972a14b65c1852d80ce14b60f5821e8907038c241cb950907019c241c21f090700ac241c8a702950bbe19182ef849a0bbe27f82ef8fc60bbe5be82ef817e0bbe1ce82ee863b078418ec1f106390bbe5c982ef97020bbe55682ef8a5a0bbe57682ef87560bbe40082ef90aa0bbe1f382ef83460bba1cec0bf073b0c8c1cec2df073b09341cec38b073b05241cec39d09070fec241cae509072004241c85509070f9c241c1a30ec10e76087839d82120e76147839d80860e76105876087172c741c5c1f305e31a7c178cb8d05e310bc452420b8392082e0d1828a83a30c640e8c82503a302fc0e8c1d1041728c4105ca5f04172984105c5f704171f8c105c1a304172df4105c5e504172004105c04304170424105c3fb15c9074618c81d1817e07460e681d183a2082e52a820b94ca082e5c6820b84160bc61da82f197020bc61d582f18f560bc63cf82f1904a0bc63ff82f184d60bc61fd840a84171e7c105c32304170934105c82504172e4c105c8ab04170b7c105c0110417082c178cb8105e30a2c178c3ab05e3068c178c82105e319b43b241d18646074612681d1839a074618c81d1904a074605f81d183a20bc617182f185be) (ReplayFast.packedGroup 6 0x212e021875c884f26bc3de4237884e08da014c0291b9d1c9e0148dcc804b009442546e399ee1b8e67c86e390b21b8e33e8b8083571c9c0d5c1ab16f905e6371817982f22e123eec9550fb914b61c0852c8e0b035438248af8c0a23223ddc4e90f751cde42f8736903b2074457481f9036207a39cc60f0e711ed605f87b48bcf01342f348018c0a20023bcc6290ef106d641381b487db032c1f645a58346169234ac4ef0d29244e5b68ae48553132c154ca310551083e0bb820e92232bdc1fe48e39e0e238e78488e391c63c0a099c3f502670fdc099490f970a243e3d4890f96ce1b3a479c85711e524365c2890d8f5224365bb86ce82fb05f4576490b8b3a07f2484c909170921de77a88779de221de78588779e0e21de793887692131ea4484c8170691159e2b38b8c920f1b74483c6650d8907060e581c1838214c2482c0c9120b02fc46549038b46240e2528b328b0f132c2c3c5870fa5240629a890189e62e3247fcb8511ff214435848fd867a3e9a47dca3511f7209457248f5870223d247cc4a5166123de53788f794be14d247ac4a511eb2cf4479cb9311e70bcc1a6480d970a203640688f190be1ac2477ce2711df053471448bf970222fe12888be87db0fb4477c54b078d23b61fb88ed87ea2b92471cf0111c721b418d48779e4621de1a1887791c621da475c38f172923a62218b9491cf144c5ca456b8ad60d3243bc8bd10ef21dc473cf530845137e26f825c91cb0d0c472c42311cb3d4c471c62f1e5d23862b0858e91bf0e8423a48dd97be1e3a46dc44111b51bfe37f8b8091b710e446dc6d911b7000c0fc48d99706236657b868a91af129416d446d814a11b246ac7a111ab07fc46acaf31665234e279853491a301640fc48cf8742233e1f8847286d30da4467cb611725232e37088ca919b010c08548cb93421b1242ac4271fb90cbe1978854917f1944158433986722df23b8cdd70ee31dc46ea44239eaa108e21188bf8c7a22fa462c25b051517262e484749173231445cc8c311730f5445c48c98086232630488c9971623261f888c790e20422462c40f118b10d423b48c383f2230e1ea88c3883211ca460c253055521763cb885c90cf05a4160456790ce159e2b38b7c917f3e9431b412182420b6a27ac4f5117f0dec45fc37d117f01ec45fc531117f228c5be48bd9fc622f6209863891770b7c19148b9887a11d245bc37508e922d612a88b586ea0ec2459c545165522c62768b8c8fab03243eac1a30fab1f5414048af946a22be4b88ae4915b2e0c455c8511157215c455cb81115715845c944e989d222ae25c8534914b1214452c21f114b01944034359843e0d660d08358913b0934191488b839a14d20c1c06d03051126224888b8f2e222e3c2888b93361b12203c553080d21be276865a8da7132c369c58915c919ee5c2867b904a0d22333c2f30ccf0bac358463f972618fe555863f937218fe57b83a48c2710d423c444f8212113e02185e4819b067c066444d8cce113633d863e8783199c1e0c67b0da50c4633d83c080a3184c028c051089d08be309822f80a208ba168c61305a3014416840f58c2603d602883108027004c07a433180261132104c05104110c0e0288302847b014411e42638c26098a012c025066118b6028862c8c6b19ec31a422d8c2608b6028822c884719ec211442b8cce10aa228c61308a118de3338636884f199c21346d78cf61b5a31ec67b0c790cf633d833c865b0144196c613065908fe028823f8c2608fa42ac6131b39212e3098d9e805300a46dc483788422e320a4c24d02930eac0a4c1491701074638c81d0904320942f2481f8e321792403c88b0a691ffe52f87ff94c2086a3fac0c90feb19bc14047eb97021fae2b187eb82220aaa1d3c3a717011f8e10d87e384461f8e01387e381062e523dec07f0d9509761cb825c8e870e043a1caad06a91d060a683fc8df701843b646f78f52225237acb930deb2ab434c4183824e060a34ac4010a5d122e337848b8e321f6a18bcb85062f05a418c430980ca07f212ec4c50a69091e3a1848a829b09740a6c14d1705004e0148013862e004e6de80138026091e6d2824797b6369a012c051004b0094123cd43048f091c184467b9eea19ee1fb8f768ccf3f4c333c1cd1fa100a601486139b26184e0d18d9480a331e4028c0510c272e2c309c61318ed014663c805180a231da009cdb700250c2631683088acf1d042b3c84b17150e763cf8318858302fc160c0cf05830724160cb8d05832c6c160c9af05832684160c07d05830c8c160c14b05830934160c72b05830f7c160c39d05830fa408f40cf819e0b060e482c196360b0605f82c1935e0b065c682c180fa0b0640a82c182960b065c682c180fa0b0652c82c194c20b062fb82c186460b0610f82c183420b0612682c185821bda27bcaad0bf5033e0e480cf89ee033e4d780cf971a033e1cb80cf80fa033e29a80cf81be033e29c80cf86ee033e10d80cf843e033e0678806893b095424e4123824607f216cc2d9170514b63fb852d85320aaa24ec0d905610e7e2c58ae481430424050c113014302841cfc05b03f10de62b38b92819b033414042ef831e1bd2105c37904172fb41bd41c98392082e10582ef94c20bbe52f82ef8bee0bbe17882ef8fc60bbe0d182ef96fa0bbe29682ef836a0c62105c2ef0417)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec0f3c9af03cf1b740f3c66503cf01640f3c7bd092906c65c081b1903606c615881b1862a06c633381ab8d2624c2059c05501670214059cb8101671514059c81b016709f4059c27f01671544059c38101670a94059c49b0167120c059c4cb01672e2c059c2bf01670fec059c2c301670434059c0410167010c059ca2b01672df4059c29901671c64059c7670167176c059c18311a101560428055970201562d180558a8a015640d805584ee015613e80558aa6015613f80558aa20156059805597160156180805597d2015624d80558ad2015615a80558996015615f805587f60156328805580aa06ae21481ab8cae06ae3ee81ab96fa06ae38c81ab8cc206ae3ed81ab836206ae3db81ab86c62e0a02acb8100ab2fa402ac2b500ab037402ac0e300ab206c02ac49b00ab234402ac81b00ab001402ac3fb00ab132c02ac51300ab100402ac51100ab170402ac5a900ab255402ac96100ab07ec02ac055035706c40d5c547035706ac0f3c3f30fb501560f38055972a015602a86fb89de14d22d4c3a10b53104423e42bf87ee0afe4b682bf87420afe2b682bf8a6e0afe2d482be86032e04180c81b06030aac180c31506030bcc180c66706030bac180c3010df70aec37dc5db0df7234437dc4010df7144437dc1e70df71b7437dc3fb0df502ce5c080b3903602ce24180b387ee02ce4b480b3870202ce15580b3855e02ce18a80b388521942042c545010b0214059cb8b016702cc3a8c3f711f502ce2a280b381661d46042875197161d4640d8751946a1d46572875192d21d463268b8c8e87206c3a1c5db0e8725042a342fb87f62532042c2fb010b02143a1c0b30e87206c3a1c27f0e8715443a1c6dd0e871b843a1c3a10e870fc43a1c4730e8725343a1c6570e8716a43a1cb7d0e87122c3a1c7ad0e872e0c3a1c0df06c517ee50f87d685f7021417dc0b305f7168c17dc81b05f709dc17dc55305f709fc17d45db8f3e151a17dc6dd05f71b8417dc77705f70e8417dc3f105f711d417dc65705f7029417dcb7d05f70b5417dc7ad091504ae5188aec810b02cc042c5a3010b206c042c277010b09f4042c2fb010b0214095c12b0bb709342edc8950bb71e7c2a3412b85b604ae4288948810b0bec042c0b3010b1514042c81b010b09f4042c27f010b04ac042c0850bb717ec2edc79f0bb7114c2edc4ef0bb70c8c2edc07b0bb7009c2edc5db0e871d0c3a8c6650ea31d443abc38b0eaf02743abc9af120d1d46572875195d61d463ab87518ea21f9e34b87e78fce1f6a3a1c3f10df5176e04485db8a22176e2dd85da8bf7206c2fdc8950bf70bec2fdc0b30bf70934191412b85f604ae059812b8b4604ae2a2812b903604ae13b812b8aa604ae13f812b92a604ae44a812b849a04ae42f812b90a204ae2fd812b892a04ae5c9812b970604ae3a1812b86aa04ae2e7812b95d604ae051812b814a04ae1ba812b87ee04ae08f812b8eee04ae095894b8cca252e365894b971a252e4d7894a8bf709342fdc85f0bf721442fdc4950bf71d0c2fdc5cf0bf717ec4acc0a50eed254e3d488d092a326bc4a8c425120d2346277852e85f7168c17dc81b05f709dc17dc55105f71ac417dc8ff05f72e0c17dc2fb12a502ce4a880b3971602ce2d180b384ee02ce2a880b3903602ce0bc80b3862a02ce0bb8952814b02cc052c0a511a1254e48489538d62254e47f895390be254e5c1895385b6254e1b18953928a254e277895381e214ba4a8c54512a30c544a8c17912a3206c4a8c55112a328d44a8c17712a32bb44a8c8ff12a30e044a8caad12891c8e0428b94862b206c18ac939062b0c54391494f8f6e1f6a4a6c109129b195c4a6c04d129b010c4a6c81f16f9252e1c8847292931ac4191494787aa251e06d810e81db2bac076c381128d036e32880db81b603b237dc7770df71bec0844869955a21a65b28aea85f70bec434c2f310d32e04434c8691725251e5c089478ca20ac24a2cb83128b2e4c4a2c59512871d541bc49418e22232249fc421171924f60b4816c9277151457644f1899613c61ca84f189e214fa0d5c1ab12771c441454315862a24ee0bc893b903624ee5b2893b8da224ee49c893b970624ee434893b85f62e0249cc17912730c54358493780f624de03e893780f224de3c488ca8493060c124493580f624d603e89358cc61b12499c80f12672ad457348e187ea2382498c3fb021d24be3cf892f904a0aea185c07d09090c1e36e889485870134086420b8802082e1bc820b8146173a097cb8d025f0474097c12f041509062e2824180c609061618241860e0906120830a8b27164c5c9444b8146112a09ec07b027924b64288b8092572dd41a4413d935e04f609e86c492530b74494c129092902de16d80b7816e0b72493cf03124f21b4780492192422e0a492c29910050e1e5c1838783320e1e57e83868b6b2e0c2dacaff0b69248e2658923898a248e26189238eba248e5c5892387ea1ce2490caf71243215c1fe491f886e247e2198b94923b1ea418c43ad95660eb2341c6831701246648c891d8196247605a891d8ca224761ea810a8b7b164c2dec59b0b7901c6077807180e207f248cc1091233044c48cc0d907a91a0e341854e922f18242f2444f836a113a076c1f901db1944076c0ed0dfd245627e8b8c81b7036c37f48c9808223263cd88c9807e) (ReplayFast.packedGroup 6 0x1b14148c07b05232e34148c3590523103c148c91b05230e6c148c29107172e2c1c5c38b075b0fc41d6c0b108fd0d661d4835989e60d661ac848485232e34148c9df05232754148c91b05230e6c148cb8b05230fc4148c47f05230dd4148c0af05232e4c148c37b05230734148c4fd05210e2e5c1838b85be0e2e128838b892a0e2e267848886970d2c1c5c411071727641c5c9df071705dc1c5c38b075b246c1d6c39b075b2e2c1d6cb8d075b0fc41d6c4fd075b11fc1d6c0b1075b16c41d6c545075b28c43e9438b93aa0e2e4f0838b8f6a0e2e062838b96fa0e2e0bb838b87520e2e18c838b89de0e2e482838b80f60e2e1ac8778869703141a5cb7d069727841a5c9d5069705dc1a5c7b506970d2c1c5c3a907170c641c5c905071701ec1c5c77907172e341c5c1a10717063c1c5c4f307170c7410f434b93aa0d2e4f0834b81920d2e0bb834b92360d2e1cd834b97160d2e5c6834b87e20d2e207834b88fe0d2e057834b86960e2e0e6838b8ba60dea1a5c17706970c6415f4321901e21a20f8cb2b03e307c459843158e320c56330894e8603209422742fb9de20bee31782fb9e1a3c82166c85b17090afe5ba8b2a854f1e8c44a429d94522e2a13fcb8104ff06641d641e7970a079e11d81e78642079e5c081e785ca079e0f38b9284ef166c24a405384ee014e029831884ef014c13bc1771709079e5b184f6839f2d842ef41b196da06c64b68ae4828f05e40a3c68f028f010c26e412d970604b635282d4824b2e04092c2b5024b2fa415740eb80b21252059c427048d02165c98085818602162c8837880bf07dc359405396de014a02ac3f10cad014e2a280539036014e029805595ca015636980558e760156518845880a7017c029c05500a709fc029c053010b25a4042c9dd010b2e2c042c2fb010b05dc484405380be014e2a2805387f6014e02a8053810a014e5c080538b46014e40d805384ee014e13e80538aa6014e13f80538aa2014e3d480538942014e5188053815a014e5768053821e014e08480538ca2014e02180538852014e5c9805380a602ce51880b38f5202ce5c080b3903602ce15580b3839e02ce2f280b38ebe02ce38d852c815b05e4056c1770691017e042805f9702017e2a9805f80be02b632880ad81fa02b6208834a80c3018c3f1405f8a8a017e40d805f80aa017e042805f84ee017e02f806189420ac202fc96d00bf0fdc02fc31500bf19345c6405580aa017e042805f8a8a017e40d805f84ee017e13e805f84fe017e02f8061856201861c0806195da0186277870a80bf0fec02fc31500bf043c02fc11500bf25c402fcb8b00bf010402fc34b00bf2df402fc77912a1015602a805f9726017e042805f9702017e2d1805f8a8a017e40d805f84ee017e13e805f8aa6017e13f805f80be018618a8061853a018615080618e6e01860568061824a014e32880538822014e0028053862a014e1fd80538212014e075805381c6014e06c805380c2014e40d805382f6014e096805380a602ce1c780b3971602ce23c80b3890602ce4b180b392ae02ce1af80b3814a02ce55480b387e602ce0d880b38f6e02ce03f80b38caa02ce3ed80b3828e02ca0d8cb8303630b540d8c2f5036307ac5ca412587f604965c08125860204965c18125854e197a056c3f7015b25b4056c64d1719017e02a805f9726017e042805f8b46017e2a2805f9036017e13b805f8aa6017e13f805f80be02b61c080ad890602b65c580ad970202b632880ad815a04964b6812581fa04b2056cb81015b0494056c651015b0fec056c81b015b04b4056c301015904b620888ce824b2e04092c651024b0fec092c81b024b05e4092c2bf015b0014056cb83015b1254056c0a5015b04b4056c125015b16a4056c9550599017e13b805f810a017e155805f8042017e02a805f9726017e5c0805f8b46017e2a2805f84fa017e2a9805f84fe017e2a8805f8362017e5c1805f85b6017e24a805f8306017e040805f814a017e015805f80be02b61fd80ad8ca202b62f880ad800a02b609680ad815a079e0f3838b88f20e2e4aa82cd87e619e20f3c3fb03cf079c166c969059b2e2c166c52f1161079e23e81e782ea23aa0d8cb81036306c40f3c70303cd06c640d81b183620b360bc82bf82ee1b420d8c651036300140d8c0eb036303640d8c3fb0363206c0d8c10903630c040d8c17b03630e840d8cb8b0363120c0d8c9630363255c0d8c35f03632aa40d8c07f03630fcc0d8c7b7036319540d8c7db0363051c059c8570167206c059c48b01671c6c059cb7d016707fc059c7430167146c059cb05109d01560428055970201562d180559036015613b805584fa01562a9805584fe01562a8805580aa02ce05981b183620afe14e82bf854a0afe15f82cd87f60b3632882cd859a0e2e214830192d20c063ee830197160c063db83018cae0c065be83018e320c0633087da859b206c166c179059b10d4166c177059b23cc35842bf853a0afe15282bf90360afe4b882bf92b60afe4b382bf97160afe0f382bf82f20afe15f82cd82e60b360b782cd8da20b361aa82cd8306176a15fc665057f109c15fc71d057f2e3415fc07b057f1de415fc4ed05990a9616d82a5892a0a960c182a5814a175a0f3c97103cf2e2c0f3c96d03cf0e840f3c96703cf0fdc0f3c95b03cf0e2c0f3c09d03cf)) (q (ReplayFast.packedGroup 6 0xbee78882fb9e4a0bee31882fb80020bee21182fb87820bee7a982fb924e0bea0d5c17903551c9e1288703817e0a2a37dc96911f51b9e18286a68da3094410846a58dce0aaa347cf0703770eb40dd467980fa087a32ac19506150cc6370833196f622520ddcf2311c9004e01480138662004e0dd80139706004e00986558ee237ba0ddc02903771cfc1984029804a00a601481bb9b6606ee32a81bb970206ee39381bb837636f232ac0250cab00a432ac5411b650cc66f383308c0f2df4303c6070c9f228429844ab89562e121c4c3890c9f0e645ca45df8436177e10f85df80ca0c72012c0250baf35bc2ebc1791ad9007e00f81fc8b7308a403f45a9899616a651888888b3701e424242479662091e4d782468b2325a4489456b917a15e22b4c7a50e69146e5c1851b90c6244227ec18103f513de03c84dd89e613761cb88a4899b2e0c266c7ad099b01fc1fe44a78e7e377a250cefb09433c3c250cf1109433c04250c86d1de911fe2af834c88d7063c235c1a108d707f4235c40108d712bc29e412982520882227c72910910ce64518338875b3d3c1d6c3a91e990e6e126839b895a0e92195c31906570c8c195c79f0657093444a431f87022b9a148c39b0523204c14842cd83461d92148c2cd052305dc148c291063f2e0c18fc2e506450a461cd8291863e0a461d4829185220cae4ec832b93be0cae4ea832b8f2a0cae428832b8fa60cae265832b86560eb64458b2a873705dc1cdc2cd07372e041cdc2eb06450c7e148831f93be0c7e4ec831f94620c7e3e9831f859a0c7e0bb831f97020c7e175831f87360c7e412831e87370a441cdc9df073727641cdca3115c90d66146835980a60a2a1a5c40f069710d423f429186960a465c6829192360a465c5829186b20a461fa8291859a0a46148839b93be0e6e4f0839b93aa0e6e0bb839b80320e6e1d6839b91660e6e2c7839b8ac20e6e1cd8b80875b13341d6c3b3075b20041d6c3f5075b22cc1d6434b86b20d2e166834b85220d2e4ef834b93aa0d2e1d4834b8696113e227846b894211ae29a846b8a7211ae3d5846b897211ae200846b80ca16e21a5c2cd0697277c1a5c9e1069705dc1a5c32306970c641a5c3b5069709341a5c34b1701113e2a28b2a87f70dd42e74359859a0d66148835993be0d664f0835982ee0d660e68359889e0d661fd8359971a0d66235835986b2129e0bb84a78646129e18c84a7849a0d2a1acc3a906b30d64253c319094f24dc253c7ab094f1024253c077094f0194145446b97020ed21fdc17707f70b341fdc9e107f7277c1fd44598f960dea227cb8d089f05dc227c9df089f0734227c2cd089f0a44227c9e1089f0fec227c3a9089f14e4227c44f08b30ed45c0444f839a113e1fd844f8cb6113e25c844f8802113e18c844f831e113e191844f8502113e126844f926e113e1a5821a87f70c641fdc32307f70ed41fdc24d07f70e2c5c043ad86020eb640f83ad83460a021a5c79f06950b364ea82cd889e0b360bb82cd859a0eb64ef83ad939a0eb61d683fb86320fee5c983fb87f611665c1845988b211ae34c846b88d60afa250c4f3171911ae0e6846b950211ae1d4846b911611ae29c846b81be11ae25c846b8a0e11ae23584a194ca12861b1850e88b32e4c22cc17708b30c8c22cc3fb08b32e0c22cc2df08b32ab45c0444f82ee113e4ef844f875a113e191844f87f6113e5c1844f85be113e5c0844f8632113e5c9844f93b2113e556844f901e113e1958af087f72e4c1fdcaf707f70b341fdc9d507f7277c1fdc9cd07f70eb41fdc17707f70c641fdc3fb089f1514227c3f5089f2e4c227c9e1089f0e94227c4d7089f0e04227c58f089f2ab4227cacf089f2e04227c895089f1e7c227ca85089f0ea4227c4ef089f12e4227cb8d089f14e4227c8a5089f099c227c9370cd50fee5c983fb95ee2cc21d6c177075b093419142cd875a0b3616683fb97020fee5c983fb93be0fee4ea83fb87f6113e5c1844f95ee2cc21fdc17711750eb616683ad875a0fee0bb83fb970222ea13bc65104ef029413b43ad97060eb63ca83ad875a0fee4ec83fb93be0fee4128ae4875b2e4c1d6c795075b215c1d6c8250657132c195c9df06572784195c89506572a54195c86f17190b365c982cd955a0b364ec82cd93be1eba148c0b50523032c148c291059b07e4166c229059b02fc166c0c9059b2764166c9df059b2784166c9d5059b1ed4166c2cd06572e0c195c6c506571ef4195c07b06572e34195c3590657246c195cb8b06570eb4195cb810657193c195c32b07f70fec227c793089f1df4227cb31089f2e4c227c4a5089f0dd42b543fb89fa0fee20f84a6875b27541d6c9e1075b02fc1d6c7b5075b03241d6c6c5075b01ec1d6cb8d075b0d641d6c9df07350b3605f82cd81920b3616683ad91961e52166c9d5059b2784166c7b5059b02d4166c291059b032c166c1f9059b2764166c9df059b05dc166c07b059b2e34166c359059b0eb4166cb81059b0b341fdc2df07f722fc1fdca3107f70e041fdc56507f7209457343ad93aa0eb64f083ad8f6a0eb65c683ad80f60eb61ac83ad93be0e6e0bb839b87660e6e191839b849a0e2e3d4834b90162252148c0bf05230314148cb7d052302d4148c0cb05230324148c9e105232754148c1770523024c148c34b05232e04148c7b50523) (ReplayFast.packedGroup 6 0x18d4037c06f0a1b02fc286c79f0a1b18dc286c213171901be05f806f8c6a01be5c0806f82d601be4d0806f80de14361d1850d95ee2cc2285c50b0a1b2e54286c50d12a50e8e3cf83a38da20e8e5c983a387461d5e140875783421d5e5c68757872e1d421d1c2ef074726841d1c6fb07472cac1d1cb8b074707341d1c777074714bc1d1c409074703741d1c0e3074714441d1c513074710041d1c3a30eaf2e543abc1a10eaf019c10d46d18f3e1b463ab86d185021b460d086d1971a084e1cb875080df05ac037c63500df1e7c037cb8100df2e0c037c6d100df1c9c037c2ef00df0684037c6fb00df2e2c037c77700df1ebc037cbf300df12c4037c21300df1b5c037c1fd00df142c037c06700df01bc3dac5050aa91ebe1d089008da32e0c368c6d10eaf25b43abcc230eaf1b4c3abc6fb0eaf24043abc3a117151d4603e875189e6177a109c5370427084c3a8c4b10dad1d0e2588536844b0d8c112464592060b6a31bc1a10c6f152414041179702045e47c811684972e04125c561049518d60b58635934218d64128635965618d60e483dc885723f4215c6450855160631a863685fb1edc17e402980521602347c7b70b0100960128dca8ba300946e442638ba23722121c24304c508c611887d686870d0c347434186821d0a11ac2350ea108ce119875685fb0bf43d745818b021eba174c2e90f6915f62be87b484ef09dc5c1486390d62e0a105c20b17251c1613787049063257c5c247dd8fba2e123e3c96d10611a9e45e8b84873728c43e341b9903206e2120c0a3048109fe175839a849302e41244193832609fa1c3c92f1709065e0cb83868d4b244c5c245f190c62e02227ca59089d0be6182893885b30f543fc424b85f22e0a0bfcb9302ff2e040bfc85f02ff20940bfc24b02ff05fc353411784a2045e182811790ae045e16c811785b6045e2f881178d4a045e08b83628177258405d45f1860a17c639b85f18be20ac20bfcaad02ff20940bfc32102ff2bb40bfc17f12cb1d2c09c495f90a20aea498ce4112633714498495d944e257638f875c924b068c492c19f124b124c492cb7d124b289c492c605124925667c9895991b63e524a9c50503f91f7636e86b0836320a40d844a19e1e12862508f028eff1dfc3eec1f504450b4e16987dc92a305344a8c4db0dfd253e0d1894f832a1d82318c6310d1d189e313875080033c1c000443188622df24a6c85f1129252e2288574907f03a441f418d831a252e12c828a8c6718cc79742fb971a0bee79782fa928301ec1bb43d187a22e12498cddf0af50f4640583d0925730a4354483187ee20c64b488308f8f132c3e3ca350f8f1f1c5c548038346200a27ecb8509fb208c27e491b832a0dfa489c6a91227308c3584911970a24463cf82ba91df1e7c49e46db83fe1b6e1ca86da91d728d4475c96915e123a63ad8aec91cb0684472c55105011f665c287d9904a1f663d481ba85f32e0417cc25105f30be43ecc6d10fb30ac43ecc2ab0fb312743ecc54b0fb317c43ecc59f0fb121ae1b1886b83fa21ae2ce82da80eb067c03a420d841a21aa46cc19f00e91f1e1c987c789e614ea24ec49d17011a065c186818f8e1a063c188d8865f2114197c9a111650c4e189832e86d71a041b5cc0d0cfd0bee1b582fa91c7073459545eb945217aa3f9c7f30d61066e078819a8fa7203c3e948d3829a234e26d88d8917b203c47f48b19bbe22c62bd8e4091432e14450c81b069121b65c2886d90360aea27dc59909f521a60bc886982d21ac226bcb9309af0ee426b4863855a218e5f382ae90930dcc1e347d3955a120a26bcb9309af135c3e9c6990fa72bd43e9cab903f50906043824181e209021e4c3bf171902ee1e480bb8c7607ea042c0bb0109049612a81248827165c209c41305fd120624082088c5f18bc3a1445184861142320c1790c831ba418c44fd89fa2e1223fcb9308ff165423f463b95ea2cc2311c849170906ee5c281bb96be0ffa08ac0d70229003e311800f8fae003e77b81ba801b2df4006c63b001b1904006c00d001f003c5ca41bb861e06ee78681bb889a00067938001800206ea003c00703f90cfe19f87d28ad715ac247485b89e6196a312c6250ead21561cb88d290931ba449544fd8f3e13f240fc44711d113f65c284fd96de13f636e8348875b0eb427ec30f09fb249c27ecf0d09f913a61cb84e88af715ec3ee47e78c461f5a2eacbeb0ba906e63cf81b88daf0d8c36bc1fd0daf138410f45d789c2175e27581fc8acf186c2b3c3330acf39e42b3c2ff0acf1cfc209c575059d01d603a821a846f08dc209c41310a906c651881b0889b159c471432f8bae0cba1d6c567075b0eb4226405191de01462eb80518ace0142117c8ef045f175c11742d191de0b462eb82d081eb175c07a42438bae090a005c56700150c6e2b3831a8c6b0eb431a422d91de08b62eb822c861f159c1874645875a1b5a196c5d7065908fe477823f8bae08fa30cc5670c310b3e47782ce8027004c322c8ef0c8916164778585802616123eec8ef1c611f5e2b38ee08fa70eb47a840298052379a012c0251b691ede0148de88f6b23bc71947af91de38d23abc5671dc51d462b38ee48e870eb47a9468f875a3d522e8c0251b6513f6793868e830f061c27e44239156108e1b18b82878302d42e842fb875a0bee77d82fb9dee))) (q (q (ReplayFast.packedGroup 6 0x1be044806f82e201be412806f817601be0bc806f822e01be0b6806f91fe01be3d4806e822f05a405dc117017705c405dc825017705fc05dc0bb038f1ea41ee417f858205fe4d08b2a82e32e140b8c1690631059e2b58b92822f05ac08bc11702cf0adc0b3c06f02cf05c40b3ca5f02cf07340b3c07502cf2df40b3c5f702cf068c0b34171965626820b3c0bf02cf2004410412f971a04be097816789ca087a08bc089022f045c0b3c80b02cf059c0b8c86702e323fc370416793422caa08bcb85022f05a418c40898112045e41282b68113045c044c08902cf0bc40b3c11702cf02fc0b3c2b702cf059c0b8c17102ff102c0bfc16b06b905c608b8171817e0cba0b3ca310111051e2798147864e047e0d0811f8976100a08bc089022f2e0c08bc117023f28c408fc11f028f1ea40a3c825028f059c0a3cb81028f09440a3c0bf028f08440a3c727028f068c0a3cae5028f2bb40a3c5e5028f1d940a3c14702e305fc0b8c29302e303540b8ca590a59059e04481679462059e08f8167904a059e3d4816782ce05c62fb81718e8e0b320b3c0890525047e5c2811f82d20c6208bcb83022f0adc08bc11f022f2e0408bc24b022f094408bc167022f084408bcb93022f152408bc54b022f1b8408bc6a5022f045c4d0411f8112047e08f8171817e05c615b81718f5205c60e3817182e208ee0b48580838f02240e3c2b7038f202c0e3c1c7047717dc11dc7471005071e05f81c7856e071e40581c78112071e0e3823b850208ee0d185e4838f2684459411f817e047e5c1811f8112047e0e3811f9702047e11d811f8f52047e411811f84a2047e1e2811f850e047e06a811f8a96047a0e3c089038f13540e3c7a9038f20440e3c1c70593188c0f3c1690645071e04481c789aa071e32081c7860a0e2a0d6c8390df9047e5c1811f9702047e128811f8dd2047e492811f823e05fe16f86e682e3010c0b8c3f50211022605f808982e202265c18089811205fe2928b8082cf05a445d411f9702047e08f82aa811302244d0415f82d2033a044cb83011305c4044c3a30113079c044c18d01130adc044c3b701130654044c525011317f4044c2c901130fdc044c35d011305a4044c9690113057c044c16701132e2c044c4c901130b0c044c04d0113071c044c1db011305fc044c021011306b4044c4eb011314d4044c53d0113022447341ad896606b61c681ac8593131c164c19505932114164c80f05930634164c6d305930c84164caeb05930e04164c3b1059313ac164c53505931534164c2b905930b2425ec46106990ec65c983b1838e0ec625983b188c20ec21dbc171076f0edc25ec16b06b90ede0b883b7876e12f625e85d589d6175629a85d5872e2e321dbc2b7076f0edc2eac5d50c6b2e4c31acb830c6b05c431ac18d0c6b100431ac3a30c6b203c31acb8d0c6b0efc31ac4cb0815175640785d590be24421dbc2b7076f219c15f41e792da079e0f383b7971a0ede32a83b786420ede5c983b789fa0ede17283b782d20c8a1d8cb93076310041d8c5d507610e8e0b883a397060e8e1db83a3970a0e8e0c683a3898a0e8e42283a38dc20e8e1d18635972618d642f86a48b032e142c0c1790b0324ac49e43b790ce0cba1d1c549074710041e4417382e62e120b8c171056d0c261a083098b020c267d2830986220a4619f8f2e823f2e0c08fc565023f158c08fc11f052324a4148c30905b905ce3cf83b682e302ec0b8c17102e725a40b9cb8b02e7130c0b9c96902e72e2c0b9c889171905c6037817182e205ce4058173955a05ce5788173934205ce3858173839a2caa0b8c0bb02e32e0c0b8cb9302e305c40b9c79f02e72e340b9c07d02e713cc0b9c89702e711ac1854171972605c65c181718dc205c60378171901605c633d817182e611ba067c2e5064502ee03780bb8176033e0b880cf8f3e033e40580cf8df6033e5c580cf819e0a464d0829196560a464ee8291839a0a465728291874216ea067c8ff019f05a4067c0cf05232684595417180de05c64058171906205c6433817193422caa05dc171017701bc05dc3a3017718d405d41398522278a05dc85f01772ab405dc80b01770c8405dcaed0177255405dc74b017704e405d46358c6a19e64b48679971619e64d08679972619e61d186798f3e19e65c18679965619e60e686798a5e19e62d48679897615b231ac9a10c6b01bc31ac80b0c6918de3cf8637971a18de18586378cf218de0d08637872e0c7231acb2b0c6b2b9431ac1cd0e1516a628485a9911e0d921d1c9a107470e8c2d4c86716550e8e1d185a993ba16a62d4863589d618d60378635901618d63858ae48b5301bc2d4c3d10b5301bc2d4c80b0b530aec2d4c3a30b5327742d4c3050b5326842d4c06f0b53202c2d4cb310b532bac2d4c4a50b530e044a143a380de0e8e40583a38cf60e8e0b483a386460e8e182889483c310040f0c74303f905c60f0817180de05c64288171901605c60b883a3817e0e8e43483a393420e8e1d185a995ee2cc20b8c06f02e321440b8c80b02e320c40b8c89502e305e40b8c1710b530b042d4c4ad1665078603781e1970607865c681e180fa078627981e183c216a63cf85a9861616a644685a9843e16a60d085a9872e0c720f0c50d03c3202c0f0c72703c3068c0f0caed03c31fdc0f0450d946a14362d48b8a80df) (ReplayFast.packedGroup 6 0x65e48d8197819a065e5be8197832e081e0d08207971a079e1cb8750832f0c040cbc91707ad00260b58009832e00262c580098012079e3958b8c836b068c0dac195036b067c0dac1b516f9076e1c081db967a0de20a5c009029705ac0a5c0bf02971ddc0a5c3a10297233c0a5c3f10297016c0a541c7860e071e44e83cc83770fdc5724007800e1cba0cbc19703772dbc3ca4197856e065e5c681978012065e0b581978842065e2b78197919e063647d8b8a829710740bd411780a2045e11681179e12045e791806e814336bc012402b8b2a00ae12c802b84b600aa037c5a1061100265b6800880cf138c033c5990b61012e5c2804b984612aa004c0090097012c033c79f062d012e5c6804b80de012e004804b89de012e03e804b8bea012e0d0804b872e012e2ef804b8f520c5a004c06f001313bc004c009009720a4025c0bf0097012c033c70b00cf124c140404b8012012e414804b92da012e037804b8bde012e277870a8057082c0fc400980de0026004802b946a00ae5c582a8801305ac004c18d001302fc004c06f0013065c004c00900571174015c3170057079c015c87500571ea4015c4ef00572394015c06700570fdc015c9690057169c015c10f00570584015cb8b005700ec015c04b00572344015c08700570284015cb930057045c015c02b0297052c0ddc76d0377142c0ddc38d0377140c0ddc18f0377143c0ddc28b037721841344117817e045e20b8117885a045e45381179702045e556811781b6045e0a6811792760a1a050c4ef01431a54050c5110143063c3f1406780de019e0cb8067817e019e004806789de019e18b806790ea019e0f38067831a019e2f78067850e019e0a68067884a019e2d8806786ce019e15e806787fa019e2fc88148013065c004c18d001302fc004c117001301bc004c1bb00132e04004c0a100130fdc004c96900131f1c004c5a7001309ac004cb8b00132df4004c043001300ec004c04b00131cf4004c75d0013068c004c71300131c7c004c4530013151c004c28100130f9c004c28b001315cc004c0670013081c004c551001301dc004c323001300240e3c161038f2bb40e3c7e3038f07f40e3c50b038f0e040e3c347038f12c411540a1837602865c080a1832e02860c680a1817e028608b80a180de02862f780a18bda028614380a1834602863ae80a1808602862d380a18226028602d80a18142071e05f81c789de071e06681c78b62071e5be81c78c12071e40081c79716071e14d81c78b260f6a050c0bf0143105c050c42d014106ee0cb81bb831a06ee05f81bb822e06ee0dd81c787ee071e2d381c7821e071e02181c78eba071e0d181c78e06071e14783228377065c0ddc18d037702fc0ddc117037701bc0ddc5ef037717b40ddc2110377068c0ddc75d0377010c0ddc11303770a3c1914197832e2e320a5c2ef029704240a5c283029723940a5c7770297012c0a5c0dd0a1500ae033802b829600ae015851c814317bc050c5ed01430a1c050c0a10377068c4254197970a065e037819789da065e0cb81bb8f3e06ee3d481bb861606ee0c78636832f0f740c6c825062d057e7d1815f85220cf208bc11702bf2e140afc1690631045e0ca811786fe045e0af811682ff0d240bfc89502ff09340f3411780de045e08b817f904e05fe4b6817f8bde05fe369817f8e760e0a0afc19502bf045c0afc96d02bf01bc0afc82702bf02fc0afca310bd9045e0ca811782be045e0b48117970a045e0378117817e045e08b817f970605fe0c6817f87ce05fe1bf817f8a4605fe2a8817f970205fe407817f8b0205fe17c817f90d205fe42f817f8b6605fe1bc817f870223a20afc31902bf02fc0afc35d02bf045c0afc06f02bf05fc0afc19502bf2e0c0afc0bf02bf0f9c0afc52302bf2e040afc32102bf2e4c0af417f832a05fe05f817f86ba05fe037817f822e05fe5c1817f831a05fe1f3817f86fe05fe291817f8aa205fe5c0817f901e05fe190817f95d605fe5c9817f870205fe2ca817f86f205fe182817f8d621b8208bc11702ff2e140bfc1690631046637d8b8a822f02fc08bc11702330fdc08cc35d023325a408cc179023305a408ccb8b02330b0c08cc195023302fc08cc6a702332e0408cc04d02330a2c08cc295023313240ed4117822e04660bf8119970204660ca811990a2046640781198232065e05f819780de065e1f3819786fe065e21781978816065e2a881978b56065e36981978642065e5c981979462065e29e819782be065e2008197832e06ee10c839482ff045c0bfc16902ff0b040bfc32302ff12b40bfcb37134104660378119832a04662fa8b8c822f045c08cc0bf023301bc08cc19502330f9c08cc82502330d2408cc75b0815045e05f811780de045e0ca811787ce045e08b811990fa04663ad840a822f01bc08bc91b022f168c08bc0bf022f065408bc28b022f0f9c08bc8e5022f045c08ccb810233094c08cc82502330aec08ccaeb023306ec08cc30502330e041bc40898236022608c835480df0224037c91b00dd04965c0812581b204920b8c79f0cf502ee187844c8113022405dc0bb02e301bc0b8c4c902e32e2c0b8c5890df505b63d4867a817701bc05dc0bb02db19545c64117901e20c205dcb8d017702ec08bca5f022f0e5c44540bb811202ee15f89a081132e14044c16f0631)) (q (ReplayFast.packedGroup 6 0x2403ac7ad00eb01d40d3c7db034f2df43374181801206060a181a680fb060403ec07d171906c613882da83030afc0c0cb75030304a40c0c18103631e7c0d8c8950dc1060615f818196ea0606094818190d2060605f818182de06060a181818362060625c8181830207265c181c98436072610f81c98bbe072603281c98de607260fa81c98392075e5c981d795ee075e34f81d788ce20520e4c2bf03932dd40e4c129039321a40e4cb8103930ed432f41b182de06c642d8b8c82d712940b54129825206c603e8b8c82d716cc5984129825205ae3cf816b857e05ae5ba816b8dc205fa094c12902d721440b5cb8302d705bc0b5c14302d7217c0b5cb9302d7087c0b5c21b02d707b42354129825205ae3cf81b0828713cc5c6412982d604a609481439706050e0a181c98302072603e8b8c830312e40c0c4af0303223436b417396fa05ce33081738fb605ce0a085f2828706c40a1c12902870fd40a1c79d02870afc0a1c0bf028726840a1c173028704240a1c04302872dd40a1c16f028724040a1c14303030e845c541438752050e182814392d2050e51a814386ae050e4758143857a050e33f8143828606065a48181830207260eb820c825304a40e4c07d171904a642b8129915604a60048129817e04a60b98129970204a61fa8129821204a60218129860a04a615f812996ea04a60b78129839204a62658129898a04a625c8129934204a610181298ec204a60948213837e084e387821386f2084e04288f882532e04094c2ab0253094c094c2710251080e0d182038586080e47182038442080e094820380ee080e03682aa839322ac0e4c58f039324040e4cb75039311840e4c8f3051d06c615f81b196ea06c6370817e82e70afc0b9c96d02e700240b9c16f02e705cc0d8c4b9036306e40d8c213171905ce15f81738dd205ce5ba8173836205ce0b981c991de0caa0d8c16b036305bc0d8c1b1039313bc0e4c535040506c615f81b196ea06c60b781b1879206c60d881c99716072616681c9934207260e48b2a859b0afc166c6e9059b0024166c665059b183c166c697059b1bb4166cb75059b1ac4166c305059b0b34178c7db05e32684178c14d05e31f7c178cb2b05e32cc4178c7eb05e32e04178c1cd05e31294178c82f05e30984178c21b05e32e0c177c1a10dad0b3615f82cd96ea0b3600482cd8e320b365be82cd859a0bbe59582ef839a2362166c9a1057d06c60b781b183620b3626182cd91122e32164c8ab06a90b0e27782c38012069a052c0a5021d04a625c81298de604a61bc812989c204a2160c601058315dc160ce5305830b3c160c54112950afe00482bf902e0afe0b582bf927e0afe46782bf97160afe51a82bf844a0afe3958b8c844b0fdc112c3f5079d069610d81a589d608920c8c191034b06940fe41ef83de213a153cf93054f11147ca41c7808624620b7c16b02df05bc0e342658dde0eb20b7c00902df1c440b7c00902df206c0b7ca5f02df1e8c0b7cb7302df05bc132c265054f0a9c15fc2bf05831e3c160c6bf05831b0c160c7db058320bc59b42bf80120afe41582bf90660afe3ed82bf8d822cda132c00904cb1aec132c6b704cb1af4132c78f04cb1f6c132c83b166d05be004816f84ca05be0b782bf97060afe008832284cb0024132c7a304cb297c132c81b04cb2dcc132c8a104cb21b4132c265057f002415fc6bb057f1adc15fc78f057f20ac3ed426596e609963d18265801209964368265860a099640d82659142099652f82659706099600482658d6e099615f826584ca1f6a15fc6bb057f1af415fc8dd057f235c59b421d907e2e020e3c009038f08740e3c819038f2dcc0e3c7a9038d079e5c981e788f2079e21c81e6857b1b844f142a986d62e2a14dc81705371c6414dc60904950a4e45588f2843b0874149c1a3057908760d8821d87ea087610e829380860a4e41082938caa2e320ddc265170506c605f81b1863206c600481b1903606c65b781b1837606c641b81b1903a06c65c581b183620a4e04e8293879e0a4e26582938ada0a4e2798b8c83632dbc0d8c3a1036106ee15481bb83760a4e149829b971a051e0a3829b87261d420ddcb6f037700240ddc81b03770a6c0ddca3103750af61858b8c85532dbc154cb8b05530aa415ec3f711f50aa65b782a98df60aa63958b8c836306c4154ca31055311cc154c3f715c90a6e004829b90360a6e518829b8f520a6e2f38108852b26bc14ac5ad16550a4e004829384fa0a4e1858b8c8523208c248428f92060a3e5c68283872e222a12ccb5f07a1092e51985e084771384379419b877e066e26f819a846f202c418420b817a082a116c1e7172508ae5b287d282cf059c1a24219891e0d12108c6430689057e2d0815f8682057e31e815f9f4a057e0af8236841713841b24203872e2e320f3caf703cf215c1d240cd82820bb2004c009019b2e14066c16f063100260b58009819a002600481e78dba079e41381e796de079e27e832a80131354004419784060c72004c0cd001300240cbc0bf032f0a040cbc1a1032f06d40cbc1e71719033626a80cd832e033600480cc82970fa446d40cd817e033614380cd92360336066814b904a052e5be814b8f3e052e28c814b82962e2a103cb6f0631065e0b581978632065e0048197904a065e05f819782d6065e14081978346) (ReplayFast.packedGroup 6 0x12940bdc4f902f70fd40bdc9af02f726840bdcb8d01b30e5c23e40a58a9202962a580a5970202962b080a580b2029615880a5886a194202cc2531169007e5c6801f82f2007e2a2801f8dc2007e36e801f814a007e02c801f8586007e595801f83e2007e00f80d9839a03665c980d98a96036200fc1cd003f2e4c00fc3f5003f151400fc54b003f2e3400fc1a7003f0e5c00fc097003f02d400fc0d7003f11d400fc8c7003f1fe400fc447003f2e0400fc01f02f701240bdc54d02f706540bdc3f502f702040bdc7ff02f72e0c0bdc06b02f7077c109416b8a2605ae448816b972a05ae10d816b804e088a06cc20301b30fd406cc1a701b30e5c06cc4dd01b302d406cc0d701b311d406cc7ab01b314e406cc06b01b301cc06cc4470e450166370805982f2016636e80598a9601660528059972601665c68059834e016605a805987ea0166087805980b6016602c80d9812e03663fc80d9970203660bc80d9873a03661cb80d99016036611b80d984ae036648880d9860a03660b58494814b1b84052c6dd014b0fd4052c179014b152c052cb8d014b029406cc39d01b30e5c06cc25901b32e0406cc27901b3043c06cc0d902f509e60bc8279971a09e6370827987ea09e615f827984f20f0215fc40f0c9509e6052827982f209e615e8279970609e61ce827984b209e65c0827984a209e610e8279860a075a052cb8d014b0afc052c4a5014b0af4052cb83014b1b84052c6dd014b0fd4052c179014b152c052c0a504f3096413ccb8104f3094413cc64b04f3103c13cc7f904f30f0413cc21d04f320941c240a59706029637080a58dba02961fa80a582f202962a580a58a9202963d480a589ba029642d80a5977202961cb80a5895e029623a80a586ca02961b180a584f2029613780a5814a0b52161c2b317190136299804d809a21c215fc4f9057f0acc5c642bd8a8a0af63c982bd971a0ace1cb8256855305d4154c16317290a5e4d4851e84c313cc12e425782f2095e1fa873484932e2c124c4650551088618282c8824f049c110c24903f9035e06b810e84070e3c101c5110a71078e5fb81e38712078e223847883af2dbc1c341ad88e606b623e81ad82ea06b632881ad88661552092c475024b111c10941198d520466614834880bb3bec250405796e60d22023cb83008f2e4c023c363008f1d54023c05d008f10041fd401f80ae007e0bb801f8f52007e405801f824a007e183801f90a2007e5c1801f822a007e1fa801f8c1e007e5c5801f83aa007e302801f96fa007e023801f835a007e595801f839a007e52f801f971a007e0e4801f8232007e1e5801f8652007e25f801f896a007a0d6c605035b067c5be4125822a049640581258f520496518812587ea04960568125824a06b613581ad8e6a06b63a38b2a80af045402bc80b00af1ea402bc3e100af0d2402bc17900af1b8402bc04300af0fd402bc10900af042c02bc057024b1ce4092c3a1171504563d481159016045608a8125835a04965be8125824a075e0d181d783ae078e06281e383c6080e5c9820396e6080e42f82038716080e18382038662080e140820382f2080e2a5820387ea080e0878203971a080e1cb817a835b25740d6c7090359078e08a81e38346078e3d481e39016078e09281e383ae078e1f381e396e6078e14081e38a96078e5c681e383c6080e59582039342080e05681a683c729640f1c74703c706b40f1c75f03c71c240f1ca3303c700645c541d79016075e3d481d7816a075e5b981d78516075e12d81d79706075e42881d78716075e18381d782f2075e1fa8860824b1c1c092c71b035904563d4811590162022040c3b301032e34040ca5f01032964040cc3701030734040c19501031ffc040c223010301ac040c1d701032684040cb1b01030454040c20301030204092c1e3024b077c092c12504432144110c42f0d15075e03c81d796fa075e0ca81d78766075e1fa81d78392075e08781d783ae088649b82218406088606c8221970208862178221900a122a109c38904272e54109c44308e9080e1fa8203834e080e45c82038a96080e20c884883af07240ebc07903af2df40ebc07b03af06540ebc00903af0fd40ebc84503af0a2c0ebc86103af152c0ebc54903af13e40ebc14d03af0b2c0ebc37503af069c0ebc25703af12940ebc29303af1b840ebc44903af1acc0ebc22903af1a8c0ebc1f903af103c0ebc34b03af0dc420641c980f207265be81c98dba24d208ac3f5022b26bc08ac9a1022b1cd408ac479022b184c08ac373022b111c08ac3ed022b0e2408ac34f022b00e408a41a787ea069e1ba81a790ca22e2091c0df0247048c29c418d8db206361dc847883030c140c0c85f0303215c0c0c261170101c603882b082ff1c542f5416f8e1e0aca0a3c3f7028f0fd40a3c3f10319050e02181438d220422094c7ad0fb5046630281198c1e04665be811997160466023829680eb158c2114009801201d640b8075857e01d603a811996ea04663cf811982fe1b8203acb8d00eb002403ac07502330afc08ccb75023305bc08cc30b023309f408cc147023101f6008832280eb0afc03acb7500eb04a403ac07500fb1e7c03ec8950dc101d603e8075857e01d65ba8075801201d6094807590d201d60a18075830201d603a81a79706069e37081a78cbe069e008894880eb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14679380518c62014600980518676014630c80518c92014631980518862014608b80519a52014611f805180a201be05d806f9e4601ba192cb8d064b1064192c391064b0c941bb43419e1a0d067858341924e3bc219fc179093d0cf620a833d92b22e4a199cb0707f90cbe0c78898865301ec194c1cd06531e1c2944213860a084e06582138782084e2de821280b3032402cc0c500b101361f8804d87220132190c4c511c1091621a8244862f0534144431182f20c460bb86aa861f0e84187c3f100990b2e0bc82cb816a0b2a185c47d06172f3c23b415782b2055e0ab8300861314d4184c4bb061312c41b24301946a0c0209bc137061304fc363430186be2b92162c3a1058b14bc162c2c50bad0bc65c182f19cf60bc639f8412859b0e5c45c400f8b2e003e199800e85970f5445b42c98ada0b2644582c989de2caa162c509058b12c429b42bf833e0afe03c8484857b215c3ee41178606045e18981178ba2045e6f181178afa045e72281178c16045e30e81178c4a045e6d781179b8a045e6ef81178af6045e72081178c02045e30d81178fce045e77b81179e16045e01481179c92045e30881178c3e045e31381178026045e30b81178c32045e77d81178c56045e02e81178c66045e21881178d3a045e695811685672d944a642a595ca0a962868b8c852b2b9414ac73b0b750a3e5c1828f86ca0a3e1b1828f839a1912142c4fb17050a0e20d828388220a0e5c9828386ea0a0e23f81f8841712e4105c20b0de509e603a8b8080af1ea402b425f9462178212ec17904bb05dc352406f8c5e01be2d0806f80de097619f825d9f420976188825d8f8a10aa12cc7cf00fd095e30d82578ace095e73d82578902114211bc3630a8507265c681c988f6072605781c986f607261be81c980f6072625481c991520b120b0c40f02c310640b0c3c102c307e40b0c25f050903662628854803f2dbc00f4087827a021e3d2847c80b32df402cc7790d89011e5c080479726011e02c82b0803f007c023c177008f0fd4023c04700fb26bc03ec9a101b1011e00f804780fa011e1ce804790ea011e0238b8c80c301dc40340478a8a011e00480479656011e0e68047803e011e02380618646018611b8061970201860308087872e021e26e80878e9e021e29c808780f6021e2e980878392021e5be8087810e058609a816181920586338816182c2095e0848257821e095e00b82578f96095e28882578116095e28b825789ae11d203ec01f00fb151403ec07d04af202c12bcb8104af06b411bc77d046f26bc11bc9a101b3192c5c6407d80c201f600f807d912a01f618281ac80c3007c030c04700c31514030c17900c3220c030c87f00c30b0c030cb2b00c313e4030c1f100c30fd4030c06100fb073403ec66d00fb0c8c03ecb8b00fb12b403ec73900fb2e0403ec07d01b31cc406cc14901b3194c06cc1cb0eb901f651a875e80c31514030c04700c30b0c030cb2b00c30734030c25d1719011e00f8047971a011e023806182f2018637080618dba01861fa8061846e018606c8061839a0186527806184ae018627c8061872e01862398061918e018623a8061881e0186021806184b2018608a806180fa0186024806080fb007c03ec25700fb13e403ec04700fb1b8403ec17900fb036403eca4f00fb1b7403ec3f500fb2e3403ec39700fb231c03ec04300fb11cc03ec40f00fb096403ec11500fb065403ec47500fb152c03ec44300fb10ec03ecb9300fb07e403ec2bd00fb218403ec07d170509662a58259970209663fc8259895a09661398259843a0f02030c32300c30654030c03900c1095e023825785662e3206cc01f01b303645c642378a8a08de0238237971a08de15984d2808f1ea4023c047046f209444a42138f622e0a0d6c1770645036645980d9852a036208cc30502330dd408ccb930233217c08cc4db0233215c08cc46d0233156c24a40d9934203661fa80d982ee192a023c01f008f0c14023c1770645007e5c6801f808e007e5c9801f803e03662a280d98012036635280d989b6036618280d990be03662bf80d98556036615880d990ae03665c180d98a9603662a480d9872e036608c80d981b206b64d081ad965606b627c81ad839a06b625281ad85b606b624a81ad86c606b60c181ad81de06b629f81ad921206b610e81ad8eea06b626787c081b32e4c06cc6a501b3217c06ccb8101b303a406c41198afe046600f8119808e04665c981198d4a046642f8119860a127206ccb9301b31a9406cc85f01b3215c06ccb8301b32e0406cc3f501b30c1406cc1f901b302dc06cc40f01b307ac06cc1df035902961288862808f007c023c0a5008f0464023c54b008f1524023c6a5008f1e7c023c7a9008f0c14023c85f008f2144023cb83008f0364023c047042715744a140d98a92036648180d98b3a036614780d9839a036623580d9895e0d92052c549014b152c052c01f014b2e04052c561014b029406cc21301b31a9406cc04b01b30c1406cc4db01b32d1406cc73701b30ac406cc4f901b30a9406cc3f501b326bc06cc9a101b32e3406cc5bf01b1084e5c082138d52084e182821389b6084e42b82138e6e084e15882139706084e15282138b3e1942052c01f014b0294109c3050d4905ee599817b971a05ee5498282814b2e04052c561014b02940bdc34d02f7) (ReplayFast.packedGroup 6 0x67c229c86108a70b345c64437970210de5c184378f5a10de245843796fa10de062843780aa10de0848437971610de4648437890610de0ab8437832610de55a84378ef613321dec19d077b05e4067419d96de067621b819d972606760ce83bd8dc20ef60bc83bd97060ef62b483bd8f261a120eacaed03ab120c0eac4cb03ab2e2c0eac1d5077910de5c9843782f210de14e8437970210de1158437971610de5568437833a10de412843796de10de0ea8437886e117214ec2df064506765b7814682672e4c099c82502672dbc099c45302671164099c29d02671184099c19d02670664099c465026704cc233c8d508cf132c233c86f1719119652a846597261196579846582f211965b7846587a62cda230cb9308c31164230c29d08c305e4230cb6f08c31194230c46708c30f4c23044678dc2119e4418467904a119e36e846782f2119e5b78467839a119e5c684678e16119e36d8467872e119e463846791ee119e021846783b20512232cb6f028d0a76370829d904a0a760bc829d96de0a76532829d88c20a764d7829d87a60a76467829d853a04ca230cb3708c312b41914459972611665c0845988b21186229846182f211861e9845d955a1176412845d8dc211760bc845d96de1176115845d95da11765c5845d89960ef222ccb8108b32ab422cc82508b32dbc1eb4453904a114e5c9845388a611665c08459955a11665b7843688a7297c229c17908a72dbc229c3bf08a72cdc229c4ad064511360d1844d832a092a221c10d08872f3c089443794622bb2219c01f10890c1e5b98307904e0c1e3d4830787c20c1e1838433860a06b2216cb73085b209c216c7a9085b0f84216c307085b0c140d6442b904e10ae518849285ff2e1417fc81b0cd10b066e382c18a821142007c029001f18b4007c313001f0824007c243001f0094007cde3001f15f4007ce4b001f03d4007cdc7001f377c007c57b001f391c007c615001f187c007c627001f1614007c621001f1864007c575001f0b3c007ce43001f1834007c61d001f1894007cefb001f18ac007c05d001f0b04007c00f05ff03d417fc57505ff0b3c17fc2ff08570b44215c5411ca5057e20a815f9f42057a048c0910857025c215c0b50ff110965b086de88471eb418b4421855a108637c82b0883b132c20ec4c315c905f60be8ae4882f19b420bcb8b082f196c20bc609082f132c3b0441389e62e32206c4f3171906ee3dc81ba87c70f8c206c55f0b1d100e39c875c87ff1bec1ffc8fb07ff0fdc32643fb83aa0fee1e183fb86a204620b7c16f1701092e39c824a87df0fdc57343e997260fa62e783e989320fa62ca88ac87a71cd41e9c39717190a6614c82b486632dcc198c33107a70c1c463439f87ee0e7a0b4cb8502d31e7c1e94009801205a65c2816982d20c620dfcda5037f06fc6d343419dee0d0219ac33517190b2e06582ca82ff1ca40bf4129903604a215ec2bd170907a63cf81e887a30f445c24351894a2cc20f1c9a1165505ae004816b93420d4205fc51102d5016605f8058824b078c0924335881e0cd2165c6e105950f6e51884f086e70dcc5c2411f89d6047a1ebc3f50f6509161228b928443215c11042b3901e0aca15ec8270579089640d822487a31e7c1ff419780ca065a183c827060d05c60b88b8483af075c5c2414382f2050a1e7c81b079d0f361fb85868797002446543c98a8202821e2c1770bd10efe0bb83bf877e0f165b583c586320f161e283c987ea01f21e2c825078b28c457243bf971a0efe1fb83bf82ee0efe1cb8734800f07d4003439182ee0e461c883bf87e21cd21dcc40f03910ede0bc83b787ee0ede3498108876305e41d8c6dd075b051c08443a5849a0e9617285b48747293c1d1ca5903fd0b0612182c192620b021cec1a1073b1524140439997260e662e683998b9e0e662ae890a858b1524162c1a109b1015e02b8b84836b06d4162c18f058b0684162c40105890e361f788de83d3209c1f0400783d2001a02fc05f07f90e1603c8b8c870709443ba40eb80b603aa0c9c1930ff90df63cf837d86fa0e0e5b7889486fb0df41c1c87b07070c141c1c79f070702b4191437f890e0f5a1bec79f06fb2dbc1a443798d9a2502015cb9300570b94015436781fe0d9a078c3f501e10dce40788f086e31bfc5c9436b92e21baa1b3c0cb06cf02d41b3c103116d066e555819b92ae2b9a0b0c18902c3062c1d240f18b1e03c61df80f1833603c626f80f189d203c61e180f18c9603c6078816183fa05860518160815702c4055c0ab08f10d5e48a835580f60d56314821a8257204c095434f9a560d3e3b78d28868f02d4462434593522cc219ec9630f9d096623683c084932e2c124c69b04931a84124c35f0493092412cc79704b10cd62198335815e0cd621b845885ab2e0c16ac25105a90bee4ca863a847f023c11fc33d05f5045e18181178626045e6d781179b8a045e6ef81178a56045e39f811788a2045e2408b8280df1874037c33500df39e4037c60100df1cfc45840019df2000677880019e1e0002024c04900df05d4037c07300df0e6404f405184c601461818051862601466d780519b8a01466f2805185fa014672480518c2201466ef805185d2014672280518c16014619b80518c4e01462bd80519c8201463008051866a0146312805180ba014677b80518682)) (q (ReplayFast.packedGroup 6 0x19bc032c05300cb063c032c13d00cb16c4032c7a50a29001e15080079726001e13f80078f52001e44280079106001e3cf80078482001e277800780be001e2658007904a001e0fa800780ca001e572800782fa001e57680079552001e1b480079706001e1a98007800e0e16258838597160e160bb838587fe2e321b4c4cb05390d4e5c1835395ee0d4e27f835380120d4e5c183538d3e0d4e34583538d420d4e0c2835386be030e03d80c39716030e5f985de80cb0024032c27f00cb220c032c79f00cb13bc032c05f00cb030c032c6f300cb01941a9c21b06a701ec1a9c1e90d89030e13f80c38f52030e27780c381860d4e18e8353872e2e320fac66f03eb2df40fac19f03eb09fc0fac66f03eb2df40fac79f03eb166c5c6419197060646337819196fa064633a819187e6064603f8191870a064658381918436064634f819183ea0642150c009054309fc150c7a90543220c150c79f054313bc150c05f05430d4c150c3f705430da4150cb8b05432fcc150c8d1054312ec150c5df054301ec150c3cf05432684150c6c505430a845c643cf82ee0e962e4832286d30d4c1b4c3f706d305dc1b4c96906d319345c6435380120d4e13f835380be0d4e265835389de0d4e4418353910a0d4e1e78353904a0d4e0bb835387ea0d4e1918353876a0d4e237835380fa0d4e5c0835397060d4e57883538f5a0d4e55a8353874a0d4e1f983538fb60d4e2d286c4854301e43c4427f848209fe412827f84fe0a865b7889484ff017c13fc27f05431634026427f82f209fe13f82a18c9a2e3213fc24104ff209413fc6e104ff2db444a40718c0601c62de80718b6601c65c080718ca201c603882ac848309340fc41e78cd6079e37881e683f305dc19141e78cd6079e496875480bf017c0f3c82503cf06b40f3c24d03cf11840f3c86f1719064e4ab8932831b05dc191405f80be013206dcb8301b7068c06dc7c301b70a0406dc28901b7088c06dc0c501b7053406dcb7d01b71a2c06dc71f0e5d029e00480a78192029e1e080a78b721b1a02fc6e100bf21e402fc88700bf1b7402fc17900bf209402fc1ad00bf119402fc3f500bf0e0402fc57f00bf09fc02fc05f014f033c053cb93014f064c053c1e7014f029c06dc14d01b7254406dc78101b7036c0c6c24f031b089c0c6c41b031b2bd40c6c18d05cd029e0bc80a78dc2029e1fa80a78dba029e23280a78afe029e0c980a780be029e0f380a7814e07e61e081f9835a07e6008828683cf0fd40f3c57f03cf064c0f3c10f03cf0f040f3c0a303cf0f0c5c641938156064e208819389de16c202fc17900bf1b8402fc6dd00bf221c02fc82500bf119402fc57f00bf09fc02fcb8100bf0fd402fc1ad00bf21e402fc88300bf2e0c02fc1e700bf031402fc19f00bf042402fc3e700bf108c02fc8c900bf017c0c941e79706079e0bc81e78dc2079e36e81e7910e079e41281e788ca079e2bf81e784fe079e1c081e787ea079e0d681e790f2079e5be81e78542079e05381e783ce07e61e081f9821207e621c81f983f20906113824188360906203824188f20906239824186a609062e2824184820da631f836997160da65c9836988e20da622e836980fe0da6226836995ee0da6140836994ea0da6227836888732e0421cc6590873016c21cc54f08531eb414342a182f20a8637082a18dba0a8644382a188ca0a861fa82a1821e0a8605a82a181960a861c082a187ea0a860f382a183f20a8605182a187862e320f3c42903cf10440f3427f870209fe1fa827f835a09fe2b2827f854209fe087827f878209fe208827f88f209fe21c827e88cb0fd4217446196ee1bda22ec4ef0a79116600f828c88a726bc229c1cd08a716bc595437f87ea0dfa21bc01f06190a76576829d82ee0a7614e8437970210de556843788de2e4a217c01f0b1d04460048d4281df03bc088c1110a750f4e5c283d38f3e0aea1dec1bb055d0cc606483318cca043a08ac80f022b1ea408ac1150663010c19843b19b4e0ec60e18da48757129c174439580b20a020f4c17703ab0fd403e41a9870206a62b08ae6833b07a45c2414b8b6e052e0a5830a8257209444a404d8dc201360ce804d82f201365b7804d877a01361da804d97020136412804d828e01362fd804d886e0136095804d809a06a61d881a9816a06a606581a986ea06a61e18b8c809b2dbc026c147009b06a4026412b825607520d4c6e1035305e40d4c0b50353032c0d4c37503530f0c5c6404d82f201361da804d9702013655a804d808601365b7804d828e01365c1804d91060136412804d8dba0136087804d809a06a63f281a9885e06a60d181a9832a1d9a026c043009b2df4026c179009b0ed4026cb81009b2094026c323009b220c026c879009b2dbc026c3a5009b1e5c026c05f009b01340d4c1a9072b07fc1cac3ab072b1c241cac3bb072b1e6c3b441a9839a06a65be81a9838206a60d4839586aa0e560ca889a809b2dbc026c6e1009b051c026cb81009b1b74026c179009b0f4c026cb2b009b10a4026c67d009b1a1c026c731009b0eac026c395009b1c7c026cb8d009b1d8c026c5eb009b01345c5405f8ef6017e02f84538d16114e357845383e62cda21bcb6f086f05e421bc6dd086f1b8421bc825086f21e421bc883086f0ef421bc19d086f0c8c21bc3b5086f051c21bc43708a7) (ReplayFast.packedGroup 6 0xc1c068c40d01a3017c068cb8d01a30e5c068c53501a3034407ec4cb01fb06e414f40d1971a034618380d1872e034620680d18166034618280d180be034641380d18cca034636e80d18a6a034626580d1883a034614f80d19716034630780d18d2e03465e680d1852e03465c080d1872e034629a80d1898a034625c80d18cca034627b80d189ba03465be80d180f6034638c80d18916034630380d1882e03460dd829881670c1c059c40d01672e34059c397016702cc29a40c3872e177a059c00901671b74059c82701672254059c79f01670c1c059c6b10167017c059c4cb01670a7c059c1e90167241c059c07b016713745c6407985be063202fc0c300bf014c02fc0b300bf2cac02fc30700bf0dac02fc40d00bf01e402fc05f01a30fdc068c82701a314d4068c73501a3132c068c0fd01a30a8c068c48b01a30e04068c7e1092d030e18380c3881a030e5c680c388b6030e4b88b8a816725c4059cb8b016702cc061c19d01870c1c061c36b0187256c061c96701871034061c66501871b74061c05f01872e34061c8270187222c061c4bb0187122c061c5dd0bbd02ce18380b380f202ce43a80b380be02ce4b880b3971602ce5c680b3881a02ce44480b38fa202ce26580b38e320a4203cc66500f31b7403cc05f00f32e3403cc82700f3225403cc79f00f30c1c03cc40d00f325c403cc96700f3256c03cc36b00f32e2c03cc53500f312ec03cc48b00f317742ef405f8dba017e5be805f904e017e02f8079912a01e63cf807980f202ce206867680bf017c5be407980f22e3202fc30500bf014c02fc66500bf1b7402fc30700bf25c402fc96700bf256c02fcb8b00bf103402fc24700bf19b402fc4a500bf15b402fc70b00bf12ec02fc2a300bf076c02fc75500bf0024059405380a6017e002819c80a7014c02fc4ef00bf017c061c71901872df403ec1a300fb086c03ec0791719019e15f8b8c80bf002402fc6dd00bf001402fc90900bf209c02fc6b100bf017c033c06700fb241c03ec07b00fb13745c6406789de019e3328067904e019e4d780678b62019e3ed80678c06019e1fa80678376019e5c6806780fa019e1cb806789d2019e08080678a1e019e0cb845880bf002402fc4ef00bf199402fc6dd00bf017c033c96700cf25c4033c95b00cf0dac033cb8b00cf030c033c00500cf2424033c53500cf037c033c4bb00cf0344033c15b00cf01ec033c71d00cf014c033cb8300cf0d8c033c0670a1d056e277815b800a056e484815b8a6a056e25d85de81a304f42ef40c380be030e0ce80c386de030e0bb809c80bf209c02fc4ef052900ae004802b935e00ae09e802b8d8a00ae3c6821a800f0fd41e24005904a001602f80058996001613f8005910a0016002800795ca001e003802b803e00ae277802b80be00ae265802b84fe00ae441802b8f5200ae002802b910a00ae01580c38972030e3cf80c380ca030e0c780c3818603462d880d1883e2e32061c51501870e5c5c6402b904a00ae0f48ae4800b0014015c1e900570024015c4ef00570904015c00700570014015c02b01872e0c061c15b01870fdc061c27f01871ea4061c8850187220c061c79f0187017c061c4cb01872094061c17d018701fc061c0d101872e34061c74f01872df4061c16501871644061c0c3089105960bb864c81a3031c068c0d102cb2c7c0b2c741051100ae02f802b84fe00ae003802b910a00ae412802b899600ae002802b935e00ae14e802b803e00ae21b802b80ce1bca002c009000b09fc002c885000b220c002c79f000b13bc002c05f000b2094002c165000b2e0c002c00500571b14015c07b005719cc015c4af06d10016004800584fe00164418005800e001627780058f3e00160fa800580ca00160cf800596fa0016244800580be0016068800582ca00165c18005861a00164428005848200162658005904a00160648005891a00160c88005850e00162b88005800a00ae0c5802b831200ae0a6802b84b600ae5c0802b849200ae379802b80ce00ae20d802b82ee00ae4a3802a84932e0c124caed04930b9c124c38104932ab44a241f582ca07d65c181f584fe07d644281f580be07d626581f5904a07d600f829c82cb00240b2c27f02cb22140b2c7a702cb1e740b2c7a902cb220c0b2c79f02cb13bc0b2c05f02cb132c0b2c82502cb07d40b2c0c702cb007c0b2c17d02cb09240b2c07b02cb1b140b2c6c902cb059403f42498012092626582498bbe092633b8249875209265f9824996fa0926124848883eb00240fac00703eb09fc0fac7a903eb220c0fac79f03eb13bc0fac05f03eb01940fac0d103eb067c0facb7d03eb12240fac6a103eb06440fac6c503eb01ec0fac5df03eb0e5c5c64191800e0646277819184fe06463cf8191910606460328191833e06465be8191910a064602f81918996064641281918f2e06460be8191898606464ab8b8a80cb0024032c28100cb086c032c0c90ff5001e00480078542001e5c9800784fe001e44280079106001e3cf80078482001e277800780be001e2658007904a001e00380658172019606880658972019625d80658bb6019610d806595ca01960be80659716019603d8065853a01964b18065970601960c8871c800f09fc003c7a9000f220c003c79f000f13bc003c00700cb1474032c5db00cb139c032cb7d00cb))) (q (q (ReplayFast.packedGroup 6 0x3a09bc11105810026004813680a30444028418b8222095a08bc111022d06260888450830b0444121416582220c4a0b0c00910b9056e0048448829700243de413f80121e4209cc0090f0904d6088822e825f044416840f5822203d2083c1110659041600481848203002424440f980121b1a06ac0090d99020600486c4800f0ecc003c081000f0324003c0070865020606a8081832a02061fa808182ee020608080819706020607c8081876602062168081877e02065b9808186da02065c68081965602063c9808196fa02060e68081972602061aa8081810204161e581058196041605a81a6820303e4080c0d502030654080c1ad02030ecc080c3bf0203134c080cb8d0203150c080c2b90023007c008c011051103f641e8b3081f3131407cc85b1719035600283b281a7002436240cf829a10a2060c57b01830b4c060cdef01831dc42ba409d97260276556809d901e0276358809d800a027604e80c19706030611680c18f2603064d780c1934203064d480c1971a03061cb814a813b203c04ec6b1013b05dc04ec949013b004404ec075013b203c04ec895013b1e7c04ec177013b252404ec2e3013b0b7c04ec2e5013b0274060c34701830a24060c2690183150c5c6409d8012027603a809d901e027644a809d8f3e02760bb809d92920276172809d97260276556809d833e02760d0809d96fa02761c5809d87ae02762b4809d971a02761cb809d89e602760cb809d8186027629c809d8a1e027603d809d8ba60276283809d826a0276338809d8d32027626b809d8db20f0a03ac17700eb214403ac85f00eb2e0c03ac0cf172501b61cb8b8c80cb024445b4053881a014e413805380ca014e03a8053833a014e1f080538f52014e1b580538dba014e3588053860a014e04e805380a601b647f806d857a01b65c0806d972601b63d5806d8e1601b6204806d893601b2029c40d00a70194029c97100a72e2c029c82700a701d4029c3e100a71ea4029c36b00a70674029cb8300a7014c060cb93018306d41844053813a014e41380538dba014e032805380ea014e0ce805380a603061f080c18f52030620680c192e203065c580c186d603064b380c192b6030635880c1860a03061fb80c1901a030626d80c18182034e06380d381aa034e06980f9851603e6082835a818303e4060c0c101fb063c14740f9970603e607c80fd844603f61b280fd824e1fc207cc00901f32e0c07cc19f01f32df407cc66301f32e3407cc0bd01f30d8c07cc6d701f30b7407cc07b01f31dbc36640bd817a03e63828724813b103404ec053013b209c04ec065013b01d404ec19d013b0f8404ec7a9013b25c404ecb8b013b0dac04ec6dd013b1ac404ec305013b027407ccb8301f30c2407cc1a101f306d407ccb9301f3136c068cb8301a30c34068c0df01a314541b0409d8012027603a809d833a0276029809d904e0276032809d87c202763d4809d92e202765c5809d891a0276206809d86d602764b3809d92b6027636e809d91fe027615e809d80fe027638e809d884e02765c0809d972602761bc809d971a027603d809d825e0276335809d864e078203ac00500eb019403ac3f700eb0dac03ac17700eb1cd403ac09d00eb01d4068c09b01a30024068cb3101a30194068c96d01a325c4068cb8b01a3259c068c95b01a30fdc068c82701a31b74068c68d01a31a24068c6cb01a31ef4068cb8d01a3062c068cb8301a307ec068c8bb01a3033c068c00301a304fc068c3fb06e101d6004807580ca01d61b5807592ce01d64ad807587ee01d641380758dba01d639a8075864601d61828075891a01d636580758f7a01d65c18075917601d60678075970201d63448075972601d655680758dfe01d60b085c680cb019403ac4f31719019607e80658dba0196413806581a2019602b806580ca01d65c18075857a01d65c9807591fe01d65c080758d6201d6455807580a601d600f8075860a01d603a80f98a7203e629a80f98a0203e625c80f98de603e621080f981f20cba03ac397171901b65c0806d80da2302032c0fd00cb1b74032c82700cb0344032c05700cb0674032c05300cb104c032c07500cb01945c9407581a201d6029807581fa01d600f8075904e01d636e80758d6201d61828075901a01d626d8075970201d61438075858a01d607c8075843a01d61588075878201d603a8101857a02da032c01f00cb1234032c82700cb1b74032c06502030404083cb8d020f2e04083c4dd020f0e5c083c4d9020f08043d540658012019603281078d8a041e235810780f61e2a080c9af02030a5c080c72d0d2d03f641382a481a30404068c0d101fb05dc07ec0fd020f209c083c6dd020f07a4083c1070273225409cc3050645041e00481078dba041e3cf8107833e041e5be81078cc6041e3628107971a041e03d84dc820303f4080c7a9085503f602980fd8dba03f60bb80fd81fa04061ca810185020406083856881fb007c068c827054902ce4d0813880bf08845c140538012014e0598053860a014e02f805380a6034641380d18cca034636e80d1881a034606880fd920e03f636580fd965603f659880fd86a203f603d80fd8f1a03f641a80fd970603f62d280fd843603f63ed80fd836203f60cf80fd84e203f60d080fd86c603f65be80fd8c0a03f634b80fd979a03f63ef870081a3) (ReplayFast.packedGroup 6 0x7e4069c3f501a7007c069c08501a70314069c0cb01a72df4069c71901a70664069c28901a704c4069c17901a71b84069c4db01a711d4069c47901a70fa4069cb9301a71044069c52101a70f8c1e0408580e202160d1808581b60216182808587ea021606980859702021607880859706021642b8085915602162178085810a0476379811d84a61162078c25108b1034e03880d38346034e06d80d3860a034e00f80d390a2034e42f80d38b66034e5c180d388b2034e277811c80e3036c038c0f100e32df4038c21d00e30884038c22f00e31e7c038c4ef00e319b4038cb8b00e31824038c23700e32e34038c65b00e31374038c4e900e30e5c038c07b00e32df4038c30500e3007c038c0d300e314c4038c9af00e3228c038c5b100e30fb4038c5b300e3180c038c071047709e4287423789de08de06d8237860a08de00f8237819208de3fa82378cde08de1438237831e08de26d8237972608de2358237912208de301823783ea08de1f4823788aa16c2117c221045f036c117c305045f07e40cc4221843a088606d8221807e08861fa8221904a08860bc822190e60886491822189de08860528221971615b210ec0f1043b2df410ec0db043b0c1410ec1f9043b00fc10ec825043b1ea410ec25f043b182410ec199043b2e2c10ec179043b1b8410ec3a1115d0666412819996de0d22078c0f103332e2c0ccc199043b13bc3364199818a066601f819987ea0666412819984be06660a1819881e303c40ccc0c50333036c0ccc305033307e40ccc8250333007c0ccc19f033311640ccc4db03332e4c0cccb6f03330d240ccc4ef0333176c0ccc0770333017c0cccb81033321440ccc5b303332e0c08ec5b1023b096c14140f181b603c601f80f187ea03c641280f182f203c643980a481b70fd406dc82501b7001406dcb6f01b71ac406dc17901b71b8406dc64d171903665c180d98332036657e80da81af02945c5405b874e016e2da805b849e153a01fcb8d007f209401fcb6f007f00fc02dc0ad00b71ea4130403f803e00fe5b7803f80a600fe01f805b823a016e003805b87ea016e412805b8216016e084805b80b6035e06580d784ea035e06c80d79726035e26d80d78d62035e15d80d787a6035e37080d781ae03c648780f081b3001c06cc12901b3015c06c403f807e08765be821d823a08760a6821d904a0876245821d803e08765c6821d96de0876029821d81b20876110821d9726087610e822f832a08be003822f87ea08be412822f908a08be430822f819608be094805684432e34110c00704432094110c11d0443136c110c90f01b1087601f821d96fa08760ca821d803e087607f821d8502087608e821d829a0876412848a8403247c100c3c1040310ec100c43f1729078e48281e38652078a08ecb8d023b065408ec459023b001c08ecb6f023b04740d3c0cb034f02d40d3c3f5034f20940d3c0ad034f0d240d3c6cf034f1b840d3c129034f0c140d3c3c3034f2e4c0d3c119034f217c0d3c0ab04b104a60bc81298dc2069a08ec7a901b1035e0ca80d78a86035e03b80d78982035e25b80d7823a035e3bf88d2814b28d4201406b82f201ae5b7806b87ea01ae412806b803e01ae06b806b8f3e01ae100806b971601ae03580a5814a04a65c68129885e04a61cb812989e604a615f81298a8604a62628129897204a6257812996fa04a61b18129849604a618e81298fea04a65c1812980ee04a6094828884031b84100c1790403130c100c3a10403233c100c9af04031ea416440d78dc2035e0bc80d796de035e02980d787ea035e41280d7803e035e49180d78b1e035e05280d79716035e1d080d7919e035e18780d7918e035e4d780d78086035e12f82c8814b1b84052c179014b2dbc052c053014b0fd4052c06b014b2e34052c397014b192c052c3c3014b103c052c0a3014b0f04052c8c3014b043c052c05b08b101ae370806b82f201ae029806b87ea01ae412806b833e01ae0c7806b832a01ae0d0806b96fa01ae125806b8c1201ae51a806b8eba01ae3cf806b90e601ae5c6806b87ea01ae1cb806b8c9601ae1e1806b90b601ae26e806b83c201ae207806b8de601ae03580a580e6029620080a584ce029628280a58dea029622080a5888a02961e080a581ae230a04ec12b013b209404ec6b1013b1ea404ec3f5013b05dc04ec005013b15a404ec949013b007c04ec58f013b103404ec77d013b14f404ecb81013b170c04e4089898602261fc842e80bf007c02fc8e100bf209402fc3f500bf0c8402fc4cb00bf130c02fcb8b00bf017c044c11b011312e4044c401011312bc044c56101130804044c0a501132094044c6f301130634044c4c301132e2c044c3f501130874044c7a901131f64044c0ad01131134044421d83c22e32100c01f04032384100c825040312e4100c40104030bcc100c2eb04032434100c1e11719046e3cf811b8ab2046e056873880bf007c02fc8e100bf12e402fc40100bf1bcc02fc05f02371ea408dc1e1171902960528b8280bf007c02fc8e100bf209402fc0ad00bf248c02fc3b500bf068c02fc7c300bf0aec02fc4d900bf046c02f41f58a7207d611d853683c30e5c3dd41bb970606ee350833283732e140dcc79f069106d63978b82834b07f40d2c18f046d0646446819185de0692088c07b022307a4040400f8222)) (q (ReplayFast.packedGroup 6 0x2e3202dc1d100b72df402dc40d00f900fe5b7803f80b600fe5be803f80a600fe02a803f971600fe0cf803f904a00fe01f8063946a018e1fa8063803e018e00880638502018e08d8063857e2e3202dc01100b700fc02dc82500b7007c02dc80100b7016c031c1d104bd016e008805b87ea016e02d8063821e018e5b7805280b72e3402dc4f300b70e5c02dc01100b7200402dc06700b7075402dc3f500b7209402dc01f00b72dbc02dc05300b7042402dc01700b7016c031c1d100c72cc4031c53500c7132c031c08700c7018c035c8410915018e5b7806380ce018e0ea80638022018e1fa806380a6018e0848063802e018e1a8806389e6018e1cb8063807e018e4128063810e018e3ae80638f3e018e27480638a72018e06f806386ca018e45280638bc6018e1b18063831e018e49b806380e6018e0d880638786018e031850a80b72dbc02dc06700b7075402dcb8300b7016c035cb930f25016e5c1805b971a016e5b7805b80da016e008805b807e016e400805b80ce016e0ea805b904a016e02d806b870201ae564806b811201ae595806b83e201ae5c5806b867a01ae04e806b970201ae559806b956a01ae2ec806b829601ae0e5806a813b007c04ec825013b004404ec067013b075404ecb31013b0d4404ec3f5013b0e0404ec42f013b12e404ec085013b2b3404ec053013b024404ec05f013b0b3404ec315013b1b8404ec2ff013b061c0594085860a02164288085905e02160ed808597020216245832e80b70fd402dc39700b70d2c02dcb8300b72dbc02dc01100b7209402dc01f00b7021402dcb8100b7214402d408580a602160ea808587ea02164128085803e0216048808591c202161668085899602163708085827e2bc202dcb8300b72e0402dc0cf00b501b65c6806d802201b6400806d87ea01b6331806d8cde01b6338806d8cba01b6084806d80da021600b80859716021651a8085810e02165b78084810f13cc043c397010f0044043c03f010f2094043c01f010f0a04043c39d010f10dc043c1a3010f065c043c287010f1d74043c14d010f0944043c79f010f2e04043c1e1010f2294043c5e3010f1eac043c073010f142c043cb93010f0384043c4db010f2ab42a740858cde02160088085904a021600f808597060216042808780be021e5c0808790a2021e06780878b6a021e3cb8087956a1a0a042cb83010b019c042c1d5010b2e4c3c9405f8022017e00f805f865e017a036c08900db0e84036c4c300db14dc036cb6f00db01b4042cb83010b10dc386406d870201b6261806d915601b604e806d8dc201b61c6806d8b8201b65c9806d8db208b2008c03f00232094008c01100db068c036c26d00db01b4042c79f010b1ea4042c18f010b0684042c085010f0754043c0c5010f2df4043c0cb010f0324043cb8d010f0e5c043c85b010f13cc043c4dd010f1454043c31d010f048c043c4c3010f105c043c07b010f1e64043cb8b010f1d24043c4f5010f14c4043c40f010f227c043c0a70259021603680858f5202160088085834202160c7808596de0216136808584f602160658085816a02164128085803e02160bc808582ee021617c80858d6202165c68085872e0216279808581a2021628a808582320a4a036c01100db068c036c03f00db0fd4036c82500db007c036cb6f00db02b4036c0a300db2094036c01100db2dbc036c0ad00db068c036c0cb00db02d4036c3f500db007c036c34900db0aec036c6e100db248c036c08500db163c036c44b02310046062801196fa00460658011816a0046064801180ce00464128011803e0046008806d8f3e01b63d4806d96de01b63bc806d971a01b626e806d89d201b6279806d872e01b62a1806d80c201b606f806d86c601b6144806d970601b6245806d80da021e06a80878222021e41686b080db0b0c036c12900db1e4c5c9406189e601861cb806180c2150a008c06d0023032c008c03f00230fd4008c8250023007c008c011010f2dbc043c0ad010f021c051c1ad01470c14051c12b01471b84051c92301470214051c58f0147028c069c0a501a70f04069cb8b01a702a42934087904a021e0568087803e021e15d80878692021e09880878dc2021601f808587ea02164128085871a035a008c011010b2dbc042c275010b069c5c64011904a0046062801196fa0046245801184ea0046064801180ce00460f48011835a004602c80118ef200460088085910e021607c808581fa2e0a036c0c500db2df4036c71300db1c64036c70900db1c7c036cc0b00db0214036cb6f00db021c036c7a900db007c036c28900db1034036c22300db01dc036c80700d9021e0338087904a021e1888087803e021e01f808783aa021e15d8087835a021e04380d383fe034e0a480d3943e1d7a043c289010f1dec043cb2f010f0734043c223010f0ae406c4085803e0216062808596fa021638c8085851202160658085816a0216182808589b602160d68085972602160388085833202160948b8c80e3032c038c13100e321cc038c39500e32e34038c9af00e32684038c3970615019e1fa8067803e019e06d806780e2019e0d1806781a6019e3cf806790e6019e2778067810a019e02c80678faa019e10d806780ce021e06580879342021e5be80878e32021e098808681a701c4069c1a301a7036c069c30501a7) (ReplayFast.packedGroup 6 0x5f4020c08b008302a4020c4550083013c020c8c70083222c020c0df00832e2c020c04300830104034c08700d312ec034cb7d00d301a4047c2fb011f177c047c365011f1e5c047c07b011f068c047c94f011f0704047c5f3011f053c36d408b828e022e1e18b8c81131ff4044c3f30fb5013e6f7804f9fc6013e008804f91f6013e4ab804f92c6013e1a7804f82f2013e029804f828e013e39c804f904a013e241804f9f42013e4d7804f83e2013e598804f9656013e801804f9a22013e7fc804f8152013e22a804f918e013e29c804f9116013e06f804f8116013e0ec804f9b7a013e043804f8f26013e17d804f9552013e556804f9672013e59d804f967e013e5c1804f9cf6013e1af804f8dc6013e5c0804f9fb6013e7ca804f8422013e39f804f8322013e128804f8af2013e03d804f809e022631c808980120226044808f8346023e0cf808f82e6023e218808f9c72003a044c1790113088c044c3650113077c044c1eb0113031c044c55501130a24044c33101131ff43ed40878a72021e0bc808780a6021e5c980878596021e22380879122021e08780878436021e00b8087809e02fa03ec38100fb05e403ec73900fb28d403ec82500fb0c1403ec87300fb2cf403ec34d00fb115403ec8c700fb222c03ec1d900fb09ac03ec0a500fb051403ec1dd00fb072c0ff402b802200ae5b7802b80a600ae0a3802b935e00ae1a8802b966200ae229802b904a00ae358802b80ae00ae0b8802b860a00ae03e802b8056021e5c580878906021e1c08087967a021e5c98087869a021e21e8087886a021e22a8087918e021e29c80878782021e3d580879122021e2898085821e021610d8085802e02160138085809e207a03ec45300fb115c03ec70b00fb23d4576402b802200ae1d0802b860a00ae5b7802b904a00ae4d7802b86a200ae598802b965600ae229802b80a600ae035802b80aa00ae3c9802b967a00ae42f802b89b600ae0c0802b96fa00ae576802b85b600ae265802b8a7600ae093802b834200ae015807d80b201f6337828a80d72dbc035c3f100d70e84035c47300d726bc035c1f100d70d44035cb3100d7114c032c3a100cb014c032c3f100cb2e4c032c8c700cb0d9c032c10f00cb0c14032c06500d72e04035c85100d703ac035c2cd17190196182806587420196008806580a601965c98065904a0196239806580aa01965be806580ca01ae04d806b813201ae08f806b87b601ae576806b893601ae042894280d32e0c034caf700d3215c034c82500d32df4034c01100d32dbc034c05300d30bec034c79300d326bc034c6b500d31abc034c6b900d326a4034cb3300d31a7c034c3fd00d307cc034c1fb00d30504034c15100d31efc034c6db00d32e04034c1c100d31c7c034c1c9038d017e008805f80be01a65c0822a80cf203c033c79f00cf05a4033c04d0565017e008805f96de017e279805f80be019e03480679036019e24180679552019e0358067829a019e3e680678f92019e1468067818a019e05a806796fa019e1aa80678952019e1be806782a6019e033807d8f4201f62f588d480d7206c035c06b00fb0a3403ec0c900fb031403ec7210fb501ae3cf806b84aa01ae26d806b84a201ae095806b80ce1a02034c79f00d32dbc034c31700d30a24034c4d900d30b5c034c4db00d3234c034cb8300d32484034c12b00d3210c034c78300d3019c034c6af165d017e008805f96de017e02f8069862e01a6144806989b201a626d8069970601a60dd8069924201a634d806986be23ea02fc01100bf01a402fca2900bf0afc02fcb7d00bf1fd402fc48500bf01ec02fcb6f00bf206c02fc17f00bf017c035c72900d701f4035c22500d7066c035c96300d7050c035c5dd0fb501a62798069844601a6008806996de01a60358069903601a62418069955201a603e8069851a01a61d7806880fb004403ecb6f00fb206c03ec48300fb0e0403ec22b00fb121403ec07b00fb0afc03ecb7d00fb1fd403ec3cb00fb09d403ec06d00fb23ec03ec14700fb1c6403ec60900fb193403ec17300fb0bec1af406d85f21dca035c01100d713cc035cb6f00d70c5c035c28900d71364035c06b00db136c036cb8300db06ec036c92100db1a6c036c35f00db2094372406b844601ae144806b89b201a60da88d280cf13cc033c6e100cf0e5c033cb6f00cf05e4033c41f00cf1934033c8cf00cf0c2c033c3d500cf2e2c033c0b100cf28d4033c5b100cf20941cf4063811e018e04b80638156018e2088063823211e200fc995003d01866de800e80bf2df402fc7290c9d016e1c782a8807f1ac401fc82d01a9007e57f8b30802300fc008c17900232094008c1770023015c008cb6f002306e4008c011003f016c00fc40d003f19b400fcb8b003f182400fcb7d003f0afc5c64011807e00460bb801182f20046412801196de0046358801185f2004602b80118022007e00f805f8502017e143805f80d2017e0d0805f89b6017e5c9805f80be01864488061970201860fa806190a2018622f806187322e0a02dc01f00b7004402dc03f00b705e402dc82500b705dc02dc05700b72dbc02dc1b900b7016c030c40d00c319b4030cb8b00c30184031c19f00c7063c031c1a100c72df4031c66f00c72e34031c39700c71374031c12300c704f427a40618022018622c806180c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6440810a80c7018c038c3a100e32dbc038c05300e30fc4038c03b00e3214c038c10900e30f04033c10900cf0324033c4f300cf17fc033c8c700cf15a4033c0af00cf1b84033c5d306f5018e27980638742018e412806382f2018e5b7806385f2018e0bb80638372018e0568063810e018e06f80638a5e018e2b680638976018e03180679726019e2d480678f56019e20080679706019e03b80678306019e3538067856a019e0718b8080c72dbc031c6a500c72094031c1b900c7136c031c04b00c72e0c031c1a500c70d8c090405b80e6027a023c011008f2dbc023c053008f0fc4023c825008f0134023c179008f085c023c387008f0814023c215008f019c023c3d1008f0c14023c4db008f2e04023c0b7008f1fe419240419a56010635680418d5e01060208008807f0ee45c6400596de0016002803f811200fe043803f89de00fe01f80478aa6011e2a880478d4a011e182804780e2011e0c7804784de011e023805b86e6016e42b805b9702016e5c1805b850a016e0fe805b8e02016e328805b81c6016e05b805b83d6016e0ef805b8126016e0a3805b832e016e02d806281270044049c08301272e2c049c0bd1719011e0448047800a011e3528047860a011e0088047904a011e01f80478aa6011e2a8804680e30224038c00500e31a94038c30500e30044038c82500e300fc038c55300e31544038c071008f13bc023c70b008f2bb4023c381008f2514023c245008f1a9c023cb81008f19440234071800a01c61b9807190ae01c2043cb7702d901c65c08071970601c6128809280bf26bc02fc9a100bf2e3402fc39700bf017c038c0fb061500fe044803f96de00fe002803f8d4a00fe33d803f860a00fe3d4803f807e01c60f3807180e2021e0d0808789de021e0438097883e2e32043c5b1010f14543d24071807e01c65b78071800a01c633d80718d4a01c60388280807f2dbc01fc005007f05c401fc03f010f2df4043c2bf171900fe412803f802200fe5b7803f800a00fe352803f8cde00fe245803f829a00fe043803f86ae00fe146803f81aa00fe01f80978426025e04980978452025e3f08097820a2baa043c1a1010f2094043c48b010f0534043c66f010f2dbc043c005010f19ec043c7a9010f1a94043c171010f13bc043c099010f20b4043c097010f021c2d8409989de026606a8099971a026603d80c2812f004404bc19f012f2df404bc089012f209404bc005012f2dbc04bc349012f1ea404bc1a1012f063c04bc305012f0a1404bc1fd012f16cc04bc5bd012f2e0404bc701012f194404bc0970133089c04cc2870133122c04cc0990137040404dc9af01372e3404dc3eb01372e2c04dca350137182404dc4830137253c04dc38102dd02660cf809996fa0266245809989de02660d08099831e0266142809983fa026604c809b85ba026e093809b971a026e1cd809b8e4a026e576809b9716026e1c0809b8c12026e0b7894e81331dbc04cc70b02f9025e0748097860a025e0cf809796fa025e04480978196025e109809781ee025e079809784ee025e0808097935e025e4d0847881270044049c35901270324049c0c501272df4049c08901270d5c049c0d50127032c049cb8301270014049cb8101272094049c6a5012705c4049c3050127084c049c2290127024c04bc0e9012f1c0404bc4ef012f0d9404bc551012f136404bc48b012f0414076408f868a023e00f81fa81171b3c045c04d112901be0bb832280a3045c028c26300a30c0c028c16500a336bc028cdc500a33794028c2e900a33914028c60b00a301bc028c62500a315ec028ce4100a31804028c18b00a31f9c028cef700a30bf4028ce4900a31844028c33700a3189c028c05d00a3004c028c33b00a31864028cefb00a318ac028c63300a32e0c028ce7b00a30bc4028c73f00a301441324089811602260a38088811705e4103408982f2022637080898c9a2e32043c41f1719021629580c081072de437d407580a601d605683ac80cf00440334069901e01a6095806980ea0d2202ac43500ab10f402ac81f00ab0f0402ac10900ab005c087404f8a72013e3d5804f908e013e463804f8a26013e448804f86ce0212013c203004f0154013c3a1004f14bc013cb7d004f1eac013c513004f2244013c309004f1de4013c21b004f2e0c013c027009f013c034c6e102b5013e23a804f918e013e223876c808310343854009802200265b7800996620026412800995da002659e8009801201060bc804182ee1ac2004c01100132dbc004cb3100132094004caed00131e4c004cb8300132ab4004cb8100130944004c05300132cf4004caa900132b94004c17d00132cac004c1cd001307c4004c35100130bec004c14700130024020cb7d0083013c020c79700831824020c1c700832334020c3cb00830204020c0f900832e2c020c3e50083038c020c04d00830e84020c90f00831254020c04100d30b54034c08300d311ec19a4009904a00265b7800980a6002602a8009971600261af8009801201a60448382809f2b94027c17d009f2df4027c04f00d31e5c07c404f96fa013e3cb804f8382013e36d804f8e12013e298804f8be6013e0ae813a80830044020cb6f00832094020c3d3008300ac020c17900833ac4020c0530083051c020c9af008307c4020cb2b0083114c020c70b0083) (ReplayFast.packedGroup 6 0x5ec00bc591002d015600880558032008e5c58023901e120a00bc52106150036008800d8076003600c800d971600360068017971a005e00b8023972608aa00bc4f3002d008627980219706008603f80218f7e008628d80219726005e1cb8892801b0064006cb8b001b0084006c017001b0074006c01b001b00dc006cee9001b3694006cb7d001b0034011c0ff0047040c011cb8d004702d4011c02300ab1b8402ac2cd00ab2e4c11540238ad20162006c019001b2e2c006ca35001b064c006c80f001b055c006c053001b008c006c40b001b120c006c3f7001b06ac006c10f001b003402ac17700ab1fcc7284023800a008e40780239706008e20580238ef2008e00f8023835604e2010c80f00430064010cb8b00430154010c02100470edc011ca35081500860298021803200865c580218886008607180218042008e011805d9ca201766d2805d946a0176774805d801a01765c1805d8d4e01760bb83ac801b014c006cd11001b00ac006c303001b0594006c3c9001b01a4006c79f001b37bc006c68f001b36bc006c019001b2e2c006c193001b0014006c80f001b055c006c34f001b0824006c137001b3794006c57d001b392c006c585001b1844006c33b001b400c006cff9001b00ec006cf01001b0114006c035001b00b4006c03d001b1cfc006cddf001b15ec006c591001b08ac006c483001b0a74006ce47001b3e84006cb93001b0864006ceb1001b1ac4006c8ff001b182c006c415001b15e4006c619001b1f84006ce7b001b0cdc006c61d001b191c006c627001b1894006c05d001b18cc006c877001b1f9c006c61b001b1804006ce41001b390c006ce39001b0b3c006c48b001b003408340558782015601d8055803201565c5805580aa018e0648063818a018e5be8063971a018e2798063872e018e29a80638196018e05a806380c6019e1e6806780be0162031cb8d00c7103c031c39700c7014c031c06700c705dc031c37300c72e4c031c77900c70f2c2684055803201565c5805580aa018e5c9822a80ab1b8402ac17900ab02d402ac2cd171900ee008803b96ee00ee029803b8076015607180559702015640780558f520156045805590be01565c9805581ca015600b8055803201565c58055945e01560198055805a015601e80558b2201562438055971a0156056805580ea015602a80638782018e2078063872e11ea01dc063007700ec038c82500e30044038cb7700e31ea4038c08b00e3014c038cd1100e300ac038c30300e30594038cdbd00e31744038c01900e32e2c038ca2f00e33fe4038cf0100e30074038c01500e3006c038c03700e3010c038cee900e30b1c038cda500e32df4038c75f00e336bc038c11700e30a6c038c51900e33714038ce3900e337bc038cde500e30014038c01300e31a3c038c57d00e315ec038d00300e33924038ce4500e33904038cb8d00e31854038c60d00e30cec038c33700e3002c038c64700e301c403bc19300ef217c03bc85100ef1fb403bc7ef00ef055c03bcb9300ef086403bcb8300ef39ec03bcae700ef394403bc34f00ef15e403bc73f00ef187403bc96900ef180403bc12f00ef04d403bc23500ef3e8403bc18b00ef08c403bc0bb00ef0c6c03bcef900ef105403bc23300ef0d0403bcf2300ef3c3c03bcf2700ef000403bc34302bd01c6412807196ee01c63d48071811601c61828071945e01c65c08071855a01c615a8071870201c612a807189b601c65738071972601c64b48071815a0b32031c03b00c72094031c01100c72ddc031c7a900c7022c031c30500c7014c031c01900c72e2c031ca2f00c7018c038c17900e3044c038c10b00e30314038c3d700e32df4038c38100e31dac038c7ed00e32e04038c1c30559018e41280638022018e5bb80638f52018e045806380e20d2201dc8250077004401dcb770077014c01dc0390077006401dcb8b007728bc01dc03b00c705e4031c6e100c7018c03bc11300ef042c03bc0b500ef0fdc03bcae700ef2e3403bcaad00ef0b345c940638076018e0bc80638022018e5bb806380a6018e01c80638032018e5c58063945e018e5c08063836e018e085806387ee018e57380638702018e1568063860a018e3d4808a8077004401dcb7700771ea401dc063069100ae67b802b81ce33e200ccb8d00332dbc00cc077003313cc00cc393003314d400cc01900570044015c8250057132c015c4c900570224015c02b0077022c01dc76b00771fb4576402b80ee00ae25d802b872600ae279802b805600ee029803b802200ee026803b8076024e3cf80938722024e2ef80938ba6024e064820e811301dc044c4bb011312c4044c4c90113132c044c393011313cc044c02b01130064044c011011300ec044c045011300cc044c02d011300f4044cb8101131554044c08901271e7c049c4bb01270e4c049c4f30127014c049c04d01270e44049c5df0127174c049c0c9088502260198089807a02260168089808a02265c080898aaa02264128089811602263b58089860a02260e18089856a0226129808989b602260fe808997260226280853880ef00ac03bc01100ef013403bc82500ef1184038c3050319018e0268063904a018e2308063860a0632015c00500570fc4015c0530057018c015c4190057103c015c071005705e4015c469005501c601d807190a6)) (q (ReplayFast.packedGroup 6 0x2e2c015c0271725008e0ac80238ad2058200dc01b0047002c011c3b30047014c011c14700470244011c01f00470afc011cb7d00471e5c011c40d004707ec011c08f004726a4011c33d00472bdc011cb8b00472e4c011c3b50047009c011c2cd004724741ee401b8016006e1d9801b80a6006e0a3801b8122006e00f801b857e006e5be801b8f2e006e34d801b82d6006e166801b9726006e3c9801b971a006e00d8023970a008e1cb8023935e008e4d08023828e11ca00ec543003b121400ec28b003b077c00ec0730401006600c8b8c80370ecc00dcb8d0037209400dc3bf0037103400cc56900330e5c00cc8ed0033132c29a400b8016006600c801b856e006e3cf801b809a006e095801b849a01ba00cc011056d002e5c2800b904a002e5c2800b833a002e3cf800b87ba002e00d800b9656002e269800b971a002e1cb800b828e002e3c6800b839a002e0f8800b86a2002e598800b8372002e0bc800b8d9e002e008800b8032002e005801d95da0076004801d80fa00760328b8a80372e1400dcb8d003726bc00dc3970037051c00ccb8500331e7c00cc1b9003305e400cc3dd08e5005e19c88a8802b28c400ac425002b2bb400ac3a3002b2cf459940139b4e004e6d28013837e0712005cb85001728ac005ca1f001706e4005c73b001728d4005cb8b00170fc4005c19d001705e4005c65700172df4005c62900171c4c005c79f0017002c009c013002b001400ac6e1002b2e2c00ac3f1002b05e400ac79f002b07fc00ac7a1002b1e3c00ac1f7002b2cb400ac9af08e5004e3708013946a004e5c5801387e2004e0bc80138e76004e1dd88c6801b2e14006c6e10691002e005800d946a00365c5800d946200361d0800d8e960036265800d87e200360068013802600565c2801583ae00565b78015815a005600a80178a6e005e23a80178b9601aa00aca35002b2e2c00ac3f1002b002c00ac4cb002b28c400ac3a1002b1d1400ac74b002b074c00aca2b002b003400ac013002b13f400acb85002b2dbc00ac0ad002b195c00acb7d002b18a400ac349002b075c00ac74d002b2e4c00ac4db002b005400bc5f3002f053c46a4015819200563378015808e0a2a009c177002714dc009c3a500270c64009c20700270cac009c011026500361ee800d96da00360bb800d84720caa005c4ef0e1500065b7800180a60006688800180560006181800182ca00060068001970200061d88001814200066d780018066000601e8001805a000602280018aaa000672980018076000600c80019e0200065c58001802e000671c8001802200060028001802600067fc8001a00600064128001946a000601180018072000600e8001802a000600d8001806e00066de80019dd200061638001822e00066e28001847a00066f280018312000617e800185d2000672480019c8a000630880018c16000619d8001866e000600580018c8e000601a800184a200060a680019706000673c8001810a000630e80019c82000611a80018c02000630d80018466000677a80019e16000602a80019726000602c80019f42000620a800080b32e0402cc6e100b325a402cc66700b306a41564055970601560cd80559242015657b8055868a01fa000cb930003059c000c00100ab1f9c02aceb100ab0bac0c64035904a00d60088035855e00d61c0848280470064011cb8b004728d4011c8250047014c011c011004700cc011c03d004700b4011c04500470034011cb8100471554011c023006b068c01ac195006b067c01acb7d006b182401ac761006b070c01ac03500ab09b402ac2b500ab0abc02ac2f900ab0e0402ac3ef021500d60298035822600d6086803585f200d61fb8035863e0ab2011c05300470034011cb81004700cc011c03d004700b4011c04500471554011c4430047005c011c01900472e2c011c033004700f4011c02d00470114011c00d00472e04011c5550047008c01ac03500ab095402ac05500b3032c02cc27300b3017c02c405580a601560bc80558216051a01ac053006b28d401ac825006b0ac401ac2f9006b042c01ac39f0511008e41280238022008e1c08482802f006400bcb8b002f005c011c033004700f4011c02d00470114011c00d00472e04011c555004700ec011c035004700dc011cb7d00472e34011c81b0047008c02ac3bd091500d640d803580a600d601a805585f20156085805587ee015600888fa806b206c01ac2ad006b0e0401ac0110905005e00680179702005e0198017807a005e0168017808a005e2aa80178032005e5c58017806a005e00d80178366005e0e180179036005e51a8017802e01565be805580a60156062844280470e04011ca3500470a8c011c58310b5005e304884c801b0064006cb8b001b0044006c22b001b0044006c053001b003400bc0e5002f025400bc08d002f203c00bc019002f2e2c00bcb93002f0f7c00bc375002f005c011c9af0047008c02ac10b00ab007402ac40500ab28d402acae700ab25a402ac3c31719008e1ba8023800a008e407802385f2008e0118055837a0d4200bc00d002f023400bcb93002f025400bc019002f004400bc375002f014c00bc3df002f001400bc0e5002f203c00bcb8b002f015400bc381002f0f6400bc33f002f007400bc069002f042c00bca35002f0be400bc34d002f173400bc4a5002f) (ReplayFast.packedGroup 6 0x2234009c04300272e2c009cf01002702e4009c0ef0027068c009c0830027258c009c35f00271c5c009c013002f17c400bcf2f002f3e8400bc34f002f10c400bc639002f03a400bc0f5002f1fa400bc051002f0ddc00bce39002f005c00dc0cd0915003e5c0800f81ba003e17b82b080130064004caed00132ab4004cb8100130bec004cfe30013007c004c17d00132b94004c021001323b4004c00700133ac4004cb8500131034004c003001339ec004cb830013002c004c00f00131b3c004c34900132d1c004cb4900133f6c004cf950013002431c400f8032003e576800f955a003e5c0800f85f6003e005800f8006003e5c1800f9fc6003e00f800f82fa003e572800f8042003e476800f800e003e758800f970a003e206800f9cf6003e00d800f967a003e59c800f9676003e358800f9fb6003e7ca800f8c7200263708009857e00265be800980020026007800986aa0026004801d935e00764d4801d88f2007600e81fa801f0afc007cb7d001f1e5c007c041001f1b84007cfa1001f0244007c859001f178c007c397001f0004007cd11001f1cfc007cdef001f0654007c1a1001f063c007cdbd001f142c007c025001f10c4007c023001f003c014c4190053103c014ce39005309ec16c402583f600961af8025935200965c5802580120096392802580f60642011c1a300473e84011c85900472df4011cd11004710c4011c00f004738e4011c48b004709ec011c27d00470504011c10f0047050c011c03f00470bb4011c6510047005c1e3401b8042006e688801b8032006e576801b955a006e5c0801b90b2006e181801b82ca006e003801b9d62006e005801b9bde006e001801b9706006e39f801b8052006e2c2801b9cf6006e729801b8c2e006e30c801b84a2006e15f801b96fa006e0be801b85f6006e3cb801b881a006e2f1801b872e006e7f1801b803e006e1c0801b91da006e5c2801b8002006e598801b9666006e1a2801b935e006e4d0801b869e006e0fd801b88f2006e7d0801b8412006e218801b830a006e07a801b804a006e6e3801b9bc6006e1d5801b9bbe006e725801b8af6006e308801b9c8e006e30f801b8c16006e313801b8c3a006e00d80238c4a008e011802b9b7a00ae2ba802b859e00ae721802b8c0200ae30d802b8fce00ae00e802b834600ae0d0802b831e00ae38b802b8c7200ae11f802b838e00ae3b0802b805600b603d802d8d7200b60c8802d8d6200b60778736805710c4015c1c1005705cc015c52d005738e4015c2f500570a9c007401d84a2007615f801d96fa00762f1801d872e0076111801d86aa007600e802b83be00ae38c802b866a00ae0e3817280470afc011c19500471d64011c75300470ca4011c1730039007e005801f800e007e5c2801f8002007e206801f82ea007e0b1801f971a007e15f801f96fa007e015801f8046007e1cb801f803e2e4a015c007005702b4015c7a91709008e1cb8023817e14e200fc00b003f001c00fcb85003f000c00fcb83003f0afc00fcfe3003f006400fcaed003f05e400fc6b1003f007c011cfa100470be4011c381004705f4011cff900473ac4011c40d00470084011cd1100471cfc011ce7b004737bc011d00300470bec011cb4b00472ab4011cb4700472d24011c4db00472cf4011c79700470844011cb8100470aac011c06d00473f6c011cf9500470d14011c57900472164011c0ef004718e4011c34f004707ec011c191004710c4011c5dd0047122c011ce390047131c0304019881a006626580199462006639d8534800f0adc003c003000f2e0c003c177000f0c8c003c2e5000f2e4c003c079000f2e04003c00700330e8400ccb8b00330044115400782ee001e00580078006001e5c18007800e00662068019904a006600c802381be008e29a80238ce6008e03d8023804600ae040802b80220132011c40d0047001c011c5350047132c011c8250047000c011cb83004705dc011c32300470b94011cb9300470bec011c02b00472df4011c0230f2d00ae001802b970600ae005802b800e00ae206802b81be00ae29a802b8ce600ae265802b904a00ae273802b975600ae0f2802b84160a72011c01102f9001e41280078002001e00180079706001e0bb80078016001e191800785ca001e5c9800785c2001e1718007849a001e03c80079702001e20680078946001e1df800786fe001e5c680079656001e2f180078712001e0038023839e008e546808a800f001c08a402180a60eca00fc9a1003f118c00fc8f51661006e315801b8c92006e4938ef88007006c001c003003f05e400fc00b003f103400fc3b3003f000400fc177003f02b400fc25d003f05d400fc163003f1a9c00fc04b003f015c00fcb81003f2e4c00fc0bf003f1c2c00fc539003f126c00fc45f0931006e41282b680070ecc001c01100071034001c003003705f400dc4cb003728c400dc73b0a69000e5c680038016000e1d980038022000e0a38003881a000e00f8003857e000e5be80038f2e000e00d80039702000e42880038116000e3d480038056000e0ac80038006008634d80218f7e00860b5802180460086166802180f600863bc80219726008610f8021804200b657b81ee8057002c015c3b300570044015c8510057022c015c7a90057014c015c1470057007c015c08f00570c04015caf70057))) (q (q (ReplayFast.packedGroup 4 0x65768001870200064768001800e00065c2800180020036006800f839e003e5c0800f893a003e128800f801e005e15880178556005e1c4801781d2005e0d780178fd2005e23d8017866a005e1008017917e005e2ab828c8027007c009c01900272b94009c00700272e14009c3dd0027078c1ae400d80120036003800d970a00363d4800d800600365c1800d80160036206800d832a0036111800d83be003600f800d8092003600c800d91da00362f1800d97260036003800d970a0036000800d801a0492004c3970013007c004c019001305f4004cae500130084004c8ed0013002c004c00700132e14004c40d00130024009cb930027009c009cb8b002716440274009803e002600c800995da0026010800991da00267fc8009a006002655680099702002604880098012004e2bc80138422004e59f8013859a004e4d08b308013000c004cb8300130084004c01900132bb4004c38100132ab4004cb8100130944004c00f0013007c004c8ed00130244004c8590013394c004c00b00130afc004cb7d001305f4004c2fb00131e5c004c40d0013178c004c39700133f8c004cae50013001c004ceb100132e14004cd11001337bc004c009002700bc009c03100270124009c0730027016c009c76d002736f4009c1910027086c009c8970027) (ReplayFast.packedGroup 2 0x2e3d4800b921a002e36a800b84d6002e182800b8fda002e0aa800b83ba002e5c0800b841a002e39b800b8e660052000c00700032e14000c00900030004005c305121900060098001801600060018001970600062068001832a0006111800183da00060ef8001809200062f180018012000600f80018032)) (q (ReplayFast.packedGroup 1 0x65c28001904a00065c68001803e000600c800195da00061c0800182fa0006010800191da00060038001970a0006001800180120006000800b810e) (ReplayFast.packedGroup 0 0x79500032dbc000c0050003001c000c001000700445c24001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000000001000100002002000000100020002000000001121200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000000001000100002002000000100020002000000001121200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000000001000100002002000000100020002000000001121200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 53, 56, 60, 97, 113, 128, 157, 169, 188, 204, 244, 249, 253] 0x2210000000001000100002002000000100020002000000001121200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
