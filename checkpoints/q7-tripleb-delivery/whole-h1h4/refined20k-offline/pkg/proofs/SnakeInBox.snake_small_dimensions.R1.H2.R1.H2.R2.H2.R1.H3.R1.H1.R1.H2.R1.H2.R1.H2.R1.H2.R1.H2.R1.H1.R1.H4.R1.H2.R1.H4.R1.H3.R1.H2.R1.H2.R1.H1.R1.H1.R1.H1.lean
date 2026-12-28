import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c629451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x11718f) (leaf 0x133836))) (.fork (.fork (leaf 0x101153) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x112a23)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e871) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc59833) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10f1a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1fb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10d197) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x5d03a)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c658c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d452835) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1d439833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844e891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b454831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11b806)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e42c839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4e01c)) (.fork (leaf 0x1762d4598a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be3446784f)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be27c4d81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x20220438841) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x1722d452835) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5563234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10e1c5)) (.fork (leaf 0xea1b432825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5589b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da334658c5)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb155b2b4)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1722a453889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be36c6585b)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e478881)) (.fork (leaf 0x1622b448831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39452865)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb956b236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e434859) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x16e2d459893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac2682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33847) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4d897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x117195) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35462855)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x101147) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1171a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a626c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x114a27)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x114197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4561234)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xd219422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622b45588d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b826))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c456831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5589b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234467851)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021c436831) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda19422825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f861) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1181ed)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1da2b45282d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1181e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc53837) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1141f5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be344678cb)) (.fork (leaf 0xda1ac3284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1101a1) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c460881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xba56d236)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e638c69873)) (.fork (leaf 0x15629c51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea1942a845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x116a2b)) (.fork (leaf 0x10e195) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043e841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x10416f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1131a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b839) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x110197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10f1ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1d239c728e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124818))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822c456891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb7d68236)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5602c)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1101e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10213d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1a233c668cb)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021c436869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da374668c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1181c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3646a855)) (.fork (leaf 0x2022043f871) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc59833) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc5583b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b897) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10f1f5)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b435865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc718d3)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11218f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2f45d89b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b875) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c456831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb9d6c236)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19a31461845)) (.fork (leaf 0x1021842f821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1c62ac51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5683d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043c841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x104147) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xea1b432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235462855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc59893) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234466851)) (.fork (leaf 0x1ea1d439865) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc59897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc33837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43685d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x1762d459833) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x16a2944a835) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x2022043f841) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181f5)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c6585b)) (.fork (leaf 0x11518f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5589b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238460881)) (.fork (leaf 0x10e1b1) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbbd702de)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab61568b0e856f2c5410a82b6857f2684589415582aa060215ec8b1179622ba153cb090f860a9a15cc2a1162108de11b8b12856f135426042b58502071a14ec29d16210ace58787190e8d0abe38c8b14812302442ee8b0e855b1c6414d42ab908e200c43842a796122654304862684a70d041294125927e04944a2429b8e8e2c3a14cc1870e221a3c34442958d5a05f2149c6ed0de6096a146c8e1127d0a260048ad514c22bd2142c76f04fd0a0e4598bc9116d0a064eb89d902f909fe46188bd030109c62b388c310e9099e3158b0884cb13dc25d425b929e096a12fc3eb07a209761bc837b02f508de11b893104b7254c0c042558c5e2c22129c33b02f5094658784f7011e09aa121c137027205fa120cb7b0e6908fe55b8aa7098108f646f88e302f908de589892d028224c2119cfb71f8d07160e28dfa845307146fc4227838a37da112c1c51be908360e28df283330664687420983323432102c1991a1508060cc8d0883ff066468341a1834234020fec1a119fd07ee0d08cfc83f3068467d41f7834233e20d5c1ab19c507d60d58ce083e706ac66f41eb835633720f3c1ab19b5077e0058cd283bb06f463e41db837a31ea0eac1bd18f1074e0de8c7683a3069c62d41b5836a312a0e7c1b5189106de0db8c3c837f06dc61d419f985a06fc0cf8c1e839b06fc60d41cb96061a7a0e4cb050645071e4158a20838b37bc0008df08387079c58641b996161b9c5cd86e48367314c62a81b18b7a2c4a0d5ccd7030e33620d0ccf519ee05d658681750d5e2c3a0cecd111a26066e0d58b0c8333340c0c58d048197182c0658b108233330c6608c9716aa3262086c10d1959002e0058cbd195a065c00581bb037a32f408c8c6d18fa323c00581bd034e32f408c8cbf194a329c64b8c99191631ec0e18c6a832f32045a98c82823332b46318b4718c9002e0e28119037a31fc0dd8c71037231840da8c51033606640ce81a10362065c0058fc51f862f82005c00b17dd065e0cb8bfc836306c460341a1834230520cec19d184906660cc8c34833706cc6214119837a06ec0d381b5036e324c64a8c81190631f46368c6f18c631746258c3d0232067c0cd8c1d183e3064606807f181504666168119184d07160de81bb034e32a46558c97193207046478c7d18de070e62d8c53168231520e0cc99192e32045a78c82837f06fc6048183181506fe0cd8c0c837b31cc0c48c748377069c0dc8c5e834f06ec0de81a7033e066c6178c311852307460f8c19181a01ec60541bd836e30fa0ddc1b5189906e60dc81b7036631020dcc1b5189d06de61b8003187106d66228185188d06ce0cc81a7186506660ce8199184506760d0819d182506860d881a1180906c60d881b31f863f045ef41b380162fb20d8c19717f5069e0cc819f184106660ce8199182106760d0819d180506860d081a71f823efc5ee41a780162faa0d0c19717f1067e0cc819b181d06660ce8199180106760ce819f1f7e3ef45ed419f80162fa20cec19717ed066e0cc8bff033606747dd8fb917ad06760058be48337065c5f941998332066c7de8fbb17b1066e0058be683332fd40cbcb0517e1002e5808be2801300245cc800a832b00245cb800a832700245ca800a832300245c9800a831b00245c8800a800f00245bf800a800b00145988006831700145978006831300145968006800700145958006800300045948002830f00045938002830b0004592800283070004591800283032c1c5818b1c82ff2c145808b1a82fb2c0c5838b1882f72c045828b1682f3002c57b800882ef2bc4005417195d6002a0b5cae90015058e573800a82bf2b14005415d94d2002a0acca670015055e4e3800a82ab210c00341539082001a0a7c83f000d053641e8006828320ec00341279072001a092c835000d048e4198006824320c4003411f8ff6000a08ec7f90005046e3f5800a822f1b1c00341158d8a001a089c6c3000d043e360800682171afc00341098d7a001a082c6bb000d040635c800681fb1adc00340fb8d6a001a07cc687000503ce342800281db1a0c00140eb8d02000a072c67f000503862fc800681b317cc00340d58bde001a069c5ed000d033e2f48006819b179c00340c38b46000a05cc5a1000502d62cd8002814f166400140a58b2a001a051c593000d02862c88006813f163c003409d8b1a001a04dc58b000d02662c48006812f161c00340958b0a001a049c583000d021e2a880028107153c00140818a92000a03fc545000501ee2a1800280f3001c2a0800480eb001c29f800480df001c29e800480db001c29d800480d7001c29c800480d3001c29b800480cf000c29a800080cb000c299800080c7000c298800080c3000c297800080bf000c296800080bb000c295800080b7002428e800a80b3143c00440578a06002202ac5010011014e27e8008809b0ccc002404586620012021c32d000901061958004807f0ca4002403d85f6000201dc2f9000100de17b8000806b0bbc0044033830a0012018c0a3000900be04e80048057026c002402981320012013c097000900960378000804701b4000402180d2000200fc025000100760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xcea1cfc39f1629068e0c381a302de05421c6cb090c060e32180c009060109961328b148547124c00483fb0a2d09565848629174a095214fcb11053e2dac15144c189822c52076c0ed16150cae195813085bb0b7458840a9831202a226bc4c11629130e2618b1489a71d3c58744cf8e962c3a266c74d161d13263a48b0e897f001c3f944bd8dd22c2a25dc0010ffd12d60c88a6c8963064c56644af800a2112256c1950a2112ae3138b088953189458444a78c522c22252c7af1621128e3d58b10894324cc589449f925e2c4a144c9b105110bfe00082fe893b24c458944998006165a0c6c18d1395123e0c381508917062c3644489830a01c2081c103161100b60c1802c83db07b4586418f8316063a0f4c1e91619121e0c3868884db09b4587426f84de2c3a17ac00705e912163728b0a89071b7c585447f8dce2c2a23cc6e1161511b60ca8aec88cf2a3458a446580122bd222fca891629116e3d88b1088b32a4c58a4457951e2c5222aca8b1629114625e8b1488870a8c58842a5854a2c4220ac1850b4d0d2e3d98b1083e71eb458841d58f522c420dbc0090a2d065e2b68b0a816707cc0598ccb198633040cb80b3199604646608cc3199a19846568cb1193a06dc64080cb1905065e09f8b08816710540ea8cad032e0d2c20a80b3036e327c64281d3078a06cc0e781bf07d2073460b8b3518310d2e20a8b091932327405981b6832f325c64e8197036d02ce64080b319050d161a2834b02f5110658a871904e510fe06380c502f510e61f7898f07a510de58583a505fa10d637c825a886720ac1464427961215a4182442595b60f3a210c2e1009604a21f4c3e9185507560ea8cb4870b0e147c64419870a3e2a20ac1d5196d06ce0d98c56878b0f1463344139626204c4d1892c849f092c5af824e86cb397c1b28e608823365c3ae8d9888173ac44aa8eb28813365c3b18d98880f37540d08dd2880b36946d38d971b32362c5be8d828807397c4628e6087eb1d1c58743f3879e2d341ec43f18c221ea21d9c7bd0f550c2612e84c485d316e44d181ef84fe0ecc0c041df83de2c320edcaa115362c820e8c3d5170a0f3a0e0c951129a2c820dec265162906ee54788e1162506ae58785d90535069e2af887083430ba45864199846208bc0bd410d86122c52083c1830aa5034658786ab0eae1d2a005c3f107e606640d081b519e606ac0ed81d10016069c0dd81bd19a6330466a8c810382041c6418c81198633046298c5501a2185c584410798b631bc0868c811982041c631410d98fa31ac63d8c91194a043465c41d183a2322c0ef81191941076e0ef811903b6329465d800b19a90fce0ce8d1c87e334bc68f41f5833a346a0dac1f507e2075465d81b503b6329a1f8ccd103aa32d46568ccf19862d5c66041d5836a328c65081c1036f067c64341b5833e0744646419f83aa0fc41f981b5036e0fa40cf43f3836631621f8c3c518d10fa6613805118510f9e6f080071bc50f9670d80051c390f8e714884d1c550f7e77584011dd90f767ae84811ebd0e161c28f8909ae3e1a1c2c38516290f5e7d381951f5107767d780091f61076e0e88c9103ba0f140dd8c6c83a3076c1eb81b303a10f5e1e28c6a8367314c0d98b09010a31520cecb0b1a22067458886cf1a250f36706882d1c1d09ae1358b0e8523365c1488d98878b318c0488c64877f330466183bd8cea19bc0c043bb9cb239b47378e5f1cc2394c5c68e4a8773156c31343b7831205fa1dac5630dd10ece40688788763267c4cc8b20875f3cf422c8f3e875b23bc2d885a687570e9c3b882c0875324ac58943a78ee61ddc13f4273962a2a245e78a90805709cc5874027804e00ac12443a58dc62c2a0cdc19b0d9e2c421d1c65b03010e86108821302f50e7e55189cd15250e76415894881ff188c16280fe8737084c038405180a22c321ccc44f08a205fa1cbc92d162505564a48155127d09e613c817e872b3cf451b8f3e872725a44b58180849b092459e824c87232c3c25c84b704d50e3e33b867916410e362d8862687171bdc3798b2087131bd437d8b20870f213c0be43859f0e3e245548b1287071d943af8b2086ef1f0c3d543758d2e280a1b9c76916410dc651c8a3f16410dbe13f887286db35346b1435f9b2e09f46cc435d961e1aac3a343538d5a0d4a1adc9491756250a1acc93516250d5e2488468853f0a7c588435588be2c7a1a9c281059f28945e48a2881db03b416743498d5a0ad219fc6cb06771a4434443359ee206447b9415581a60552199cf3d1e7e2914523818085f320ac17c433185c204ca197c181101a24d2196c9af12890cae5a2812c86532a64191ca8d17822a4a188ce831d310c3e77c818d1df50c2e7c8830a861b0aac0be42eb85d63e6a185c2eb1f310c262618b750975054e0a6815310dd0a8658882a116e60a72182cb090f8617fc31441218242048c437430195ae1f7457a42fd96161b8c08486e085f70bec58542e585ca2c2a17dc115021e1b7a17cc2cd127d0bde58a84f7056d0bce79e84531e7d0bc6415893e85df2204449887285db21c45e5886e85d73e540c98f9685cb03ec07e86de85bf1c94391817c859b23ec16642dd8f5a2f043d942d39182293443942d181c20602167c0e50dc10b3647c817c83e307c458642c794ae11aa160c8bf11822c820e4c82f0391)) (q (ReplayFast.packedGroup 6 0x17e66cb87751b3117de3458486835717640d58101099917963aa85e48beb06040f7880d0be72e7c43b45f18122179a2f7cb0f0eae16222f6c573050517ae243817c88eb123423b84748bd3066c58545e785b604a22f2c75b1641178e7548ebe8bc33afc76945df8bae05f22eec3470b15176e58882db053b06a414e432186420bfa2e9c81f1292053c45c45cd8b92096c4a245cb84fe060440f88b88b9317442d045c7901e21d204ec479013a11fa2e2ca5104e1170e79085c19e6a3d1a2dfc3fd07e516f629f83df05d6141c0e6830b03f9112e2258b1e8b6b065c17645af8eb206022d5cd751b1516a64398bc310e9169e2d984148b4b12442c645a38eb2174426645a184b6060440f89488b3f16bc20a459d8ace21cc05283a48b37045c08284d28b3321c404f8878865f2c4c11b825b0b720cba2cbc25b0302203425045959626204c55a83968b2715a452888708b23175420a458f961226842b48b090b761f3c255458d835211a22c5c1a9092e11a22a9c553161d02de05b80bb02f509b61368b6104dd08ae116822b0a15162635584d28a031c942bf857d05bd129613f87650a0107560ea8bb70949161e11182210a1516162ae81068b070b5c154458186ae2c322bfc6cd0d9605f22bec55f020d15ee0b7848e86771b2c19d4579961216dc32c82668aef060413f8821117115d64e789d102f915b640284ba8ad706a458587bd03360d2a2b0c47d0a99154e2e687590999124e4e784928aa328cc51a818086ef06a4585819b06ed153e0d88b0889272024249454d88d62db4239454b8fae1ee416e45498fb22c3a2a3c22d045605ea2a2cb1509aa0884228416d82da123a2a1c47d08d500e601c81ad0059150630684148a1b268c589450b869a0d3c0bd450393a627540be450185821d7c13f44ff904a12ea19cc47d067211ba27ecf191e6513ee78c8f2c844b3c2c770822489d33adc76544e79d1a3a9a272ce8d1d4113867328e7a89bf38ec72743e79c7639521f1c3e707c5136e6ce8db2880f36746dc43b38766361a1f2cd711b0d0f366b88d8c83ff07fc6b1420d9a4a34fa0cec19d1a7107e66928d38839f073c2818ecc839f073c2808eb8839f073c27f8ea2839f073c27e8e8e839f073c27d8e7c839f073c2038e66839f073c1f28e50839f0f340e781f9041a38121e6c3cd1c79073e26d81cf09d2372a26dc3dd09ce36d21eec3d709ca367a1ebc3b309c236221d9c3b309be35ca1d9c1ff09b635920ffc1f703fe353a0fbc19d03ee34ea0cec1e7033a349a1c2c1a9162206bc1d98b0a86a7018c02f8352867f061c4ea8723067d06563e88195133e29545598aec864f1f9c35243158a1a0c9a165c50b0629082628582ca833f067c10441bf833e32c40df83dd1991079e0cf81e707ae32ca19ac3350709141628283848a130cd4284453f8a0a142229ecf3b1e9914ee79c8f4c8a733cec7a545379e723d2a29acf131e4d14ce7898f248a633b5c114452f9d5e3b12296cead1d8914ae7578ec28a533ab476145279d063a6a292ce851d31148e72d8e708a433974738451f9cb639ca28ece5d1ce5146e1028e46838b36fc0e245199b82071228bcd951b5114566c98da88a2736546d545119ad635f2005c00b1ab5082665881e6833f08240cf8c888413321464f41dd9f3e07720fecf9d03b907d67cf8fa2839b3e747d140b38166350a005c0b3001635120dac1cd1a5102ce28881f5041207f405981b519e114460e68d2c8a1f073469541dd9f420772175cf9305d50e167c283848a133e0c1c244199f021062283cf7f08310cd67ad83348a0b3d6419a43e99eae0fa21efcf5507d10f167a883c484533ba411442279dce089a187cee5061e0f7c779430f861e3c02281ceb50a033a7c27fce8b09fb39e427dce63080f39341f2c3cd1c71081670582048403382410041fb9c0e07ea1f1ce0303f10f3610683e307ca38041e68e1087cb0f9470f43e387c638b20e2cdd1038907ae6e781ea83a737340e943e79b92073a106c4e9041a0f9c6e384071bad0f9e1f38de489d336c4273cd9b09cb3614270cd6f09bf358426dcd4b03ff34dc0fbc19d1a45079e66381be833b0f740ce81ff03ee33a466281e6833b067468a43dd995e0f5e6428c9a836730640d94233982e06ca0eec23303ba0f5c7d641dd83ba3ed2119c23307ba0f5c7d543dd83ba3eca19ac3351ede0f747b24335866a3de21f4c3e91eda0f747b143e9866a3dda1e2c3c51ed60f747b043c5866a3dd2114c22907be3bda114c30f1e09089e11383df1de9089e1878f02844b08941ef8ef0844b0c3c77f4205840a08941e68e18844b0f94713420587c638d2100c201040a0f3470b420587ca3892100c3e31c6507ee0fd8201079a3852100c3e51c4507ee1f18e3083f307e40fd83cd1c2507ee1f28e2083f30f8c71741c5838a07e42038dde83f30f9c6f641eb845207ac2038ddc83d70f9c6f541d3844e074c2038dda83a70f9c6f441cf844a073c2038dd8839f0f9c6f341cd839a08140598ced03f507360ce8d18837f06fc10081f903d633aa0dfc19d1a2d06ce0e983c50366073c0df81cd07d113667b38a631ed106ee26a84eb03750e6e0c2808f073505460c381a502da0542249c00110a6209c3ff4071830a01dc0384401880225b41ea43fb830a02ac0478070875b06141d6433b830e) (q (ReplayFast.packedGroup 6 0x180612d81811046252228bcb11019219f2289c5170a26365c6cc8d8f1b062df46c04535931e23a44c540d5894e035425545338562087415441a382b6068a298ce5f11b63982162cb0b030600b40be81970d0d08962988224845308a411241fb845214ca0e9c1d303f502ce0598d56844b1b1429a42058d8a3c8a0e7c2c51d6e3b420d9c2250c0206cc35081ce8403080430082051c911b1e1008e44861f080472142c5861e1b1a113ced5044d0ae658582c50fa62c2205fc70f162202fc16d82b88e0f018c3a04583856202f40d485828db72384383466985b61b6a310c8470c41070e0d281c28b0319a458a41ab83562c3a2a5c19b0b01150638585b30a810d062a58b1080730d0401c4561867a1582370c4630dc1127624e8b1283d307a458641d583aa2c423bbc7090d1e1b2c243449391ce124a106c50f04191dd6046812e87b71c141ed4773954e115a3b8c58f16151db62b288768ed72c5447086688ed311f423547659da6089a3b1c8e112891cc64708b148d271a4c2434707954e1c1c54a43db8b661cc2065c3fd07b5030606080cb1611164e40985928ebb04bc59b81308eb314c4299475188162c4a3a7cebb0e9b1b1c767830e8713351c1c48d4884db09b458744359a8e352431e84348e971c5c38a817c815304540c0401b803a006c00b8277015100c66618143198100be017803083e707cc5df84a28bc33aa42f082268e93397c5c68e6089d313a4112438790a20e1a3a3cf151e3900c601882488b3f1c142eb859e8e8308f42d3473d961e3604208873b9b163682221cb0b0ad2110a340cb0919321a022e1c3df04f31b142e140a9848602a213bc27704f11ce658a84f7042a130238fcb0f0bae1c7c14d473391e223d40be473191ea175c20a44099b2e3664204876d1641198e23d8662880b369c2028d811b151cb6119862503010ebe58489950ad2129a1aacf3d1e7e0ebc1aa42d18c46133416889428e570a0454a40ab815602b40bd46e188c205fc52286e08e533d1c7698f35044e1c9e3628f208e4316dc0c0470f8c2a184c0be46ff82522d2409546fd812224fa2bdc1a50af51bee58886150dcd1bd604889428dd726b449f46e780c201743738b108dd31f641fa404980920caa2a7c7bf0b7612aa042c0850a9d1b9e3de857f09451b963868aa715291b8e38c8a948dc3000c0c041ed905212ea0efcb0d03da2cdc0ef456d909e15b21b5c36b163d1b7e16282468dbb024409846db9622068417086b303a91b664d6839c8daf208c4a142a7961215a415346d3939a2a52368c60902722c22014c12d005204a2367c4031cd1053e43c8599029e06021d1c659074500ce123803304951a0e09d813d163d1a0634881e68ccb135433245738c1e1b342b9857c8cab2c4c55386828c0b2c4c340849e89b3136432a45bd89b216f2282c4d90a0914c63028530844b3c1c3028224878b13641e2430f8c0a0c3a287c6a10a1d0f8e30083e283f718040fd43dd8d4206cc1ee8db884031804100451b8c02146a0dac6a1036902ce35080b287671a840d983b287af1a840d983d6833b06cc350819c8d9306cc35083dd1b6507de35081b303ed079e35081b303cd046635081b30231144600585108a7f136429f433589b20cd2284c4d90a110fa626c83e887bf13641ef45359e0e14d2299cf070a65089e30282268453181476c82288d8f3c1c78746c59e0e3c42361c6030c0e05f2360c81516251afe589817d0d72200c1cb46bd86be369235dca6308d118864138620893b127c5e1849c8d7323b4477817c838712440b781c28cd32a8c33441f1961612f45da83a483d307a45b681f08d6f125c0d684688d6b365c1478d988d671c6458746b18ba2250a14fcb1105620a7a330ccc30cc2330216bc551139a0b3a152cb1103520b5c15244438f9e11e216ccb1105b202bc22141ff83661a8469a81fe8d5f2154352c9ad131506c640a81b1072d0d961b28e531c6e38fa29ec4d91e6e194429e850907be1a76175850706161a72351c847109605f234cc0bd05620a7a005c6a11a3e1a6400546a199ca059467346018c022c4a34fc9a716111a767d281dc8d3306d405945978b2e2c4a348ccc3027e3302344c0b500fe05f230fc98f0c3d168e2d18b0e8d0f1a3c23c46858cba197c5904683962620542dd83968d032e941ac467f905628b233ecb1103520a8616d82a08cf721cc0938870863f0c7c17f4123829e048c4a140a38146027c254466f898e13122e3c27f0b8e06022fac27f0be919a64e684668be717cc43c46679186185a332c4f70989198e23b8b1e853b2c4416b829c8ba724fc2e9894901a6060232bc5d9127d195679b853d0b7a19467a38f4905e63ca4798420b9a8e082c6a442339b2e1d9c6cc41bf9a6a07e20cfce911d4a3aea08cc19f023206fa0d9c233032e06ca325c27f0b51190671f8e528c7b351c3788d488c73254c2e789448c5f3c74798462d8ed60602189cb13102a2c04189462b839a07f2314cd6d1ae9189e26a84c48c4b365c3b58d9887273ac41c98eb28c47133408083f481b30d6406c83968c43200c25d461f902a166230ec219043605ea054c08d0151186e30b8b0a8c3322cc5e388b48c2f159c52b85a88c171a3c0be41178202045c51146059db6143476e46019bfa20546ff444b889a112a2fec94901a624fa2fdc8131405) (ReplayFast.packedGroup 6 0x88441c46938d263cf2468ca3d1e7d1a763ac8ebf0d3910b60a1842c919f36b442c48cd9b42101a408ce9d1d491b4e12d8551102206021eec2df0da5074e1ee81d28a9f153c58448cb8aa228aa463c4d508a11b5e263825b0dad22f608a8a229177254c250482386da0f32196c06f06591c4638887c88c570f7c1e2862a9023208c40884ae903739ac40d48b38342116a456c2430eb922a6042849c8d0f32b408c44199986051c660430b866a0f14175841903ea0c2c0ee44638d0e1362230c6830259052e40688bd10ed0526660814902950ede79e8f3f0666118c23083b6914b0b84094419f833e1d321f8c7d907e11c0e1028f34815b1c0c05648019cbe39843d888008137026c25546e1948e1b82367c6cf1035228e7298892889b1374226842a9143203c1af8da0913f36ec3f0489d9aa2205a44ac2750495224e734881a91230884111817a911f0c3c0e98278911b3a44752456593421592349c6931e7d222e1b68d7691030db41f245319cbe398429888d7164121fe1e2887588320c2a435c3e509b5219e734881b1d2120c6551883090c70a3c002872c901f35dc4074861800a0efa2e0c7271efa1702407cd810e7a362c407485f9e3a2176752874e90b336dc0e9407380e6122234ec7650a6e1c9c2e0cf351e8e0f7c34e414b82962c7a2dec5370e4e17042de469388c2118c0bf42a196220324150456584fe15922e5c25b0b96060413f8bc7101a12ba056c6ad0d2500e602580ad00710e9e16a812c850b0e9c14248578d56291c511484f95662abc590484582fa15062ea8540895b0fb4256484387da2c7a26bc4ef0996135a270c4df09c1210640181ec865b01a412d85cf065920fe4dd8438907b254c24e483b82ca12f241cc15b091d196e2b1865b04a920d6411835a8bb72c4406485da8e2f1a5425e46c587460952358c9530d61099e38b86c48137026c13340e181c209fa0f5c83503d520de4d3899107a11b162eb86c48b5f18242d74835934e26441e944ff901213fa093c5bb024d18ae19a84190c551b4e47086d2906701ac037882e9063204c1cb48279012209c25d428f9b2e0a3c6cc482f8aa228ac16788210d560602414c6ab059d15962d4856503dd06260c481808cdf13bc337481f812a12a240eca3d14862c82400c8c903011ebe41587ae8c570bac185862a8f5f26e435ec5d90d41141e283830a84f320047c78278836720043d786bd036507164008f8f038913667c784d88a7b3e3c29e41ff8d7a1ebc0ff45bd9f1e16f2270c80109c10f763d786bd07b9149e40085268623200418843b38f5e1af41d943d78f5e1af41eb419d8f5e0672364c7af0d7a1b220fbc7af03ed04663d7811886db1af41b645118d7a1442005c6bd001635ac6bf42eb9f1e0baa185cf8f0615206e4008e7e90331af46b448178d7a359a2cac8011d01115627584d508a9049e4d085948147028c12d8181024e12821d5c82b14550a161d582850581130e58a84c316f211422d7c3fd079d0f661e88b5107b1131e3ab85ae885b023409540578852015c2164431962a131c261805308611a767c785090d3920561af8d80901f368c6b683e490170a1c58f4407880e074a403c56703011f9640987e48e931d247254801962639d44728e768e373644202428f851e0a2c0bf46bd9aba085c6af421f961e360c6c786bc842f087c588871b042e2c3a3ffc43116be10b23fecf310ff73aec34347f99d7e170a3fbc7271e691fd6429885502f9136e26d83e28fe7208445a47f19ada0d7c6ba873a8fdf0ff405883d28fdb1ebc656869103ed1fae4a18bd112811fa61be83ce8d03056c0a841e78f5e079c34047af99020304641470b9aee362c3d74709861e395a1d4cb13134216ec1d445c38eca170a330c7090e1605f20f3c1e70232198465647e796260f4c1e789a311fa0d623f2cb13131e0d623f1c85710b612aa3eec1a5035a09721fbc3f707c20f4a3c0c1d31b4236da3afc75f09151a1e3a68f1c83d72c4c2dd87dc83a71e040e941b38f0206ca0e2c7810a2636440e28da50a3636ec29181eb06220c3c2948e570eb239b429b8e810d0e16f21f1c78107c51f863c081ea8a331e0428c47df8f0207123eecb13154e0e5a3ebc38b0905031e063804b005911260b984488fa7120433d87d18ad22c2a3e6cb09134215a425547c9962a2a9c47084668a4b0d1c24b846884f338fc72c83bb0a3a3a042928e950a523aa43ac8ebf0a6e1d9413c85bc8f8f2c5456d88f308bd18a66d28405082218a23e0c27f03de159c2d447bb89ee288a152c5d70d410a7658882a516960a7237ccd470df235223d9c81f129e25223d8ce5f11a239823d7c35f1b4102a604e80a908fd1eb65108bd314451eae00a801104b91ea679e8f3f148e17aa369caa30da51c7e0d0871e8f4712f45cf847e8f3f01b403a85968f371ee43e28b2080fb01f45894721800a0602389c091051908de12d86010ba2251203ec721046d006e03e801a84eb09ec13a8b1e8e231c44389817c8f231ab4243478b923210523c4cb090ce6159425446718cd619c419947819b8a0ae46e140b3816634d469e45eb9e7a1b8479f45858c0e1612281c5030bd51de60508180806b091c01a824886370c6c17f47418c1a183c0be46c58b621052350c93f179a2502154c1a905511a1e74a8f471d523cd475f87650e4d)))) (q (q (ReplayFast.packedGroup 6 0x125c23481a9137e2c2424b8469034a015458a8b0f0e321f642ec84cd03562384239841d082e0ff424b89a50d820fcc01d80b708c210e403b80250be6166412481230c5926fe3e185ff05b912b636083f3007602dc25649578352255c2b543db8c260f6a4dec4b1164126d60cd8468854f2c242dd82a69363184446249ab833614924d2c48108e51286197825b0941231638087d90ad5211611e8844862f06b418b446f890211ba01bc6c1092e11cc2308481006e231202ac34700a9118e4808e910a3a149c2958ea91d4a1d64231499b890e0cec0b2842e862b1ef436f41038576040a0c7c6ef0381015624b8315170211ca029c05300aa063a18ac3150076266a18ac9ab131e135418a84510446013c360849707fa118401b88c5173e26924d5c6c1135616fc01d837b08c126ae58485691342269624b82ed090211ca135cb0f05c209aa4cdc37b08c1265e0df8d1e93273d3c1ef4991840607a24c6c80f04ce05f20f8c56304aa02840f8498187160e92264c4c9099e2efc58748c586c62124462887892ff02444b9c22300e122b630a86130ad9187e46e80b1130e25f430f89490d42096c048818b115916fe1a385be868b13542ff87c30986114458783450fb225ba4b8c1ad034a09724b7c96d033611a24b6c217043a0d2a0ecc1d905e90d161108223068923a62b3886e91af0b2c1c0426b961e13dc0b9826a8a93085c10a854903a91cee6ba873b10b106fe10681bf102d235601f88d68cdf02bc3374043834a08840b78838807f00fc021836291a3294c23948c98d5217da357c19b08d1118624b86b7062e11a21f8c8d11e790c5618a8b0908c218244c888e915b61f0c1a384970b1611a4239819b06ee0b7438c81a1161e1abc584860907e11abe1fe804f0af2000435782de8af306b40d2817b087e2352230c31516120d1c360849708d211cc3ee848107b2269c1a8856905d90fc658487c30cb612044d0856911c2109c2bc82fd0c7e180218bc1a502f50c561a38497062a1f74234431589aa118458787191192263c56d83470d82125c2c5846908e61adc2b081a50336120423d847701620fc41fe80cb009e0f84424887912d600dc01f831302f60c5c1118315098a072427684f3074d25ae02783fd118a0d8a337c1a905b614ca230c347092e11843ee846888c308544648347092e189c33784f508e611ec23b846115b618444d788490a69118617083fd0162013c23048c9868e125c46487dd08d123261a383fd07e5063637b838b014202940e0818c86eb15441ba47b193ae18823bac1370ee9116e2518bb108b51cb658a89cd0881147e72585230a3e397c73087b11cae2324187872d124336843f048e791ce2c3a353c30f12411a3669a83b28a071a9c346850292d326ec350454f9612181c2a74965828e05fa4b1c5d90999187630e82a88fdb2c2464c87ec87532f341d449619cda149a4afc4db082224124aec9050766104426d495b902621c2441c849110621e24acce4b080613824abcbb308b5251e1f583d887f30f841fc83d480fb251c03e43438e32119a18fc343063d251e406860489c71cb4001828e895b10e406c41f589c612b20eec1f503b924e64a28bc7128524de048875c817f275c4ec80be926b024437f493389d62a9c2614833909a11aa1fdc215069e0fec285482f906620bc13f8619012621da0a4c149198524c6062839a925f2ad441ec5b91079036606c814f06b116b64a985ad093924b613f85770ae20a0a113cebb044d247611983be819702c406548bb8d8e395a1fdc25d0f3d08b611683fa89a3134448e456d8aea15b40be48098b6e22ea263c6150c261c3c2ba880903d907f638084c70e6907360e681fc912b2b6c42a885307b9118e75f876508c503be1f680ef112924ae2f284cc92531cf442c455d914221622a7cb09134215742a74927978e1ac2492c11903f1248672b891f9cda20620dec25d0379247626586828f5b20ac3d648a19ada35d41e688a092373aac75f49178c32024c2d4418d87620632488c80306b1242e1f3840311250c2e7a1830a8e73135439c49098c2623ba482cd6d07ae136c40a83e284a308b412844a1974e128247cc953128d094658782e104a1202e037806900f9099e30182668ffb365c6cc829110151f7e3fe8f428a333a4447c8f1c863f0de418f41a38432068a100c519040116563ef82008a37146428d42eb8fbe146a0fac2eb03e9073617581cc8a4f165429349018b2a3a5a40cc5951d2902ce05988188fc336f43f048179aa6205a447c88f161d028e0518b128e231c4458a45af818216ba418c98f1376268c4d083d501622c22413c83116250fc61f88b108cb7196c58447d3939e209a27fc8df09fd135e26b8b148e0f11f43e9458380ba1c1a164c20f0b050ae615c82c8815b27440564127824e2c4a2b9c84b0ae5070e0e18b0c901f1c544e886ad0675072e0b281ca8e171c2c40744638e4e3aec23148ff82ca1e423fccea90ff123e63a684e71d75055679e8f3f148e0552477c98f0d490e9e34183a7163d23ae0d08028911f360c10f870b1b7636dc3f0888e809304e402448e78d5a1ba23cfc07707f50ef658484a90f3e0ef240ec81d1e7d1ba658785d90dd1236e26a845091b30c6417f48d7848604b246ac08f0251169e2eb85a68d930314039c08900e50f8e36483e291a7) (q (ReplayFast.packedGroup 6 0x3b1c7bd87c30f7a1df464c8d6d03fe22841f288591c7e0eec72c88190a3a3aa4188852f1d7e1d643b2872709b23c743a68ebb1d4a3a4448584db04661ad43fe85eb05ce09e437f8f290122287415641e1873e32640ff870b10b238fc1dd8e591032147475483110a5e3afc3ac87650e4e136478e874d1d763a94748890b075e0e1c6b684db03c218f434641e183d60cbc24e872f0139075e0298b15068e04c424b846917821dac2b08e3708e611ec23b8f151a3e06d4059800b08163a1c74e85dd1b5a107435788fd1e9e2b6c7638ad715a23dec3e484671ada2a646bc851305d6075c0298b15026223f41a384971782119c2b085dd083a1abc56b8ad103c20d0418f41d7995a013c1fe80b10fde1a44415811908720fdc0df8d751b22101444f830f03ae125c1a3882b07fa013c47e82e10dfe15e4048803d12860a344b58913113621e20ebcb0f1b021ac40eb87c30f72326429881ff0a4222841f2831110b214a471f8759077620647548ebf0eca1c9c26c8f1d0e9a3aec7528e911216136c11987fd05ce1f0437f889b0e25075e68f8cad023206fc6ba8d811b162c3c0da80b31af23644202889f061e1a44005851305d6102c74e839f070e32646d081ff10b2075c1d7cb0f1b020e1c435439f8ad2039c17e875d03d61bd21c3c2330ffa07ac173893512850c7e54c89b910560b8c2b987b1058218e41ad817d121a246448988c911d2165a0f0c053162a20ac32486470519075e71f890b077639642314153921a244c2f94131868e04c458485af0f86125c357841d0ac21f342b489a10b6e0bf41d282550142060440682ec8263014c58a8adb0b7d0166553832e80a7054c1a38bb3130a25d424b841d00a61abc58487c30ac22c243e68569075e16dc17e83a50cf61de2029c153068e2b6c4bd849708e611a402987dd0d6e0c9a029c3470fba032c02c80b107fa013c019832105fe0c6423b831f021a1a8404886ff026207840eb82e704861a0c0b0805283d725440f543279122236a18fc34706421af458784d50985054e0a98a7f07fa0d1c24b86af083a11cc23487dd0b7e0f641e78b0901821f0c4d3856904aa035417e83a501420604300889b0e0d054e1a3815306f20dec23041cb9342164a0a9c497068e107435783fd0b7e0f641e78b09018203143e1882b02a611cc230800103960d1c24b8b09134e10741cf41cb83962c243e18497083a1abc1c3842d161e106c26141cb8b1e15a423c82fd01d6072c19389da82a7125c1a3831f10560ff41e780c10b7e2c241ec89a7009e0e7c21b8b090f861abc35885610ad2095417e83a5118e02844b78181082e054c5124437961e13542614327864e2772216c7c3131a1ac42ad82fd0da6222411b441d890211ca20bc17503421cfc0f4894304b6158c21b439f96121f0c2b08b090f9a15a448382ec870f2c240f8431f868e0ff41e780c500660c7c23043818f9a15a42db82fd04b620d40c04325961217fc3e182fd06490dfe3568776864b2c243e186c480670d1c0194313962a1c345538456860f10b44b242e38b2226e441585d51232252a108c2110d010b2e0bd83a10d010a8e4d0856905d900ce24b86af0065093658a871908ad09261268249010a1f32101c20302fd00ce2b08032841318f437c8600806f267c01b41c98c2226bc0e441eb929a096c2b3898083930e1c29a41a7962a1c343b9414f8ae61ec416f41358abe0bf202ace3f0776396440c851d1d52149c297869c807f1754140403b962a23841cf403380662c244d085690d82125c4d282ec806f2b4454f846c806700cc4c78055162a23843608497134a053c01d804f131e0a040c283fd006d00ee3e387230e4a0b7c1c381ec806700cc02a8b1511c2125c0d3803300aa2c544708497009e0b842df87ef07fa02c401f803b06260b2c1c0837f011e008401281350486038c0c582a913462c5447086c1134a11cc20e8417048e1ef43868aa70942116c3f3856715a22b5c4a8894d1301069e02782e10b7e0ff401f86ff00760c4c0478208829f21440d34123963e09d415d824a81e713e417182a28067125c0198b8108e500ce02a8b15161e1c640198adb092e053c24b8055162a2c3c01989a5131e03cc4708adb0d820ff444186b10245053e58487c30c1216342514123809e00fc360898f110602c430f866902522354048818b0fd61a844bc814e81e72c5458787190f8e23844d786e91432195a019c033024601545878033162a1c643e4849711c22a9c23481a508e612042c587d903561ba446289bf01e61d045848561023e0ff425641238ac20ff402a8b1511c21b04091849707fa013c01f847309021b0405885bf087200ec23080230eba0724121886f0316159c25041239612163c06081ea8067048c01942b9916604a2104c8d706fd0726058849707fa013c01f8b0f12d620b4358827f0316222412186dd0d4100ce2b080550d82125c4d2830700662c242b489a105d900d60e48247006a0c9410482b88067125c1fe804f007e2c5447085bf01621fbc01d831305960e041bf8077004600943ae824301c600ca183c41708e5048e24b8055162a2c3c23481a90fb226fc584812300aa2c54587871907fa0fcc01d8461030a239c3514123961e1f6402a8b15092e11a40d481a5137e2c24091830707d602dc1fe83d28247015458a8b0f0fb2) (ReplayFast.packedGroup 6 0x13c37f809111c220ac4a18261162a23843d888ab113615f428080cb007b1e2c22b4033909223ba012c053162a23840a780530012008458a88e108ae0b8c2b980ca804711ec16181f4801300f406080e7009e00244158053162a23841fe82e1025202444a1832b0042120423e805b092e008402980e7162a0304027800911c20ff41708129012220ac1468943090211f40118e371ada144465681190a1e02cc6bc85131a3e06fc6ba8d91080a146c23d847712fa3b1c01d8f15081600a474e832b1ef600cc34882c9009236b4349889f061e00947948f4f01c61c646c187f110b2015474340e39c6e35b408c850f016635e468f81bf1aea3644202889f061e1444289851b1ef609cc0958c991d0e07fc2ae805480b72c243e186030c0e04ac2b489a1019611643cc891905fa0ef201ec49708e50096079831d0d0613741224023962a25ac09087b11136157c16f815308ad00260b08053162a008458784410bba36b46b680e7195a046428780b31af236046c78d1f037e18a444f89d913ae1b0c64c8b090d2207fc45088590d8e11f471b8e3f0776144428982011cb21474293847b08ee12041f2870f1d8e1cb478a871907fa03047bd8e9d081620ac0dd85290eb2016c794800901c6175c2bf847d1c6e3b1c7a7804f0b7e00f4743846100aa01dc01180251e7a09bc20786de8013120423e847708f638dc71f83bb161e014c010872d1e2a2c5422089d913ae1c3c7638e590a3a149c74e840b0a521d6402d8f2910561b0c58485dd1b5a3d3c7bd8009140e3a1c79f805482c3125c23940e3961e2c54470824d051a250c489890d1112226c2f9405b80a62c5458780210e3206ec415844113b2275c3878ec70d862c242ee8dad1e9e1cb478a83fd009e03040198a1d00120c7421e842b02c2090c096875d0342024414d4009961e014c58a88e10042102c74e80371c6e1c641fe804f1ef6125c1b18e8710323aa475f87650e4e14f478e874d1d763a94748890b09b6038c004805b05ce1abc37f838701221dec14d412b934215a40b48803025505a630187c30afe1b0c07584788257047c43840e381c61ff2073c053162a183c07387230d72053a073c60d0c1e014c01080ca81c70d9c07340cb962a0a04139405380a6032c584858f0b5e1f7429240538a4a038c1fe89ab09aa013c0658b090f86014c10b80210066125c0d681a9034a1f7418485af08a207cc3348b0f0af2000446c82df0ab609544d283a508f205a40b283070492095c09540e38a4a032c4d58b090f8617fc029849712e20d14543865b161226941c040cb8a4a1f7402980cb0e1a085c26a8450819700840298259039213541fe804f034a06b410b80cb08a2038c35941c989aa085c22887230e4a072212cc7dd0b7d014e010849704b2014c58487c30c1226d42c584a2848b04ec09e824302c210a4215845d0cc502ae055817a82ff23fc215412585021e42055c891015601ca029c49708d2014c0bf89ab04b200841228385130e25dc3de8497134a16741fe804f12ae068437f8091032a25f44c1861303521bec3ee84d504f21ef43ed86a1128a04940f58883122a244c1254279961e130c499872a84df179c15c424b8d2a07f2122c49708d2014c33784d507fa013c12c8021006606b40d287dd0196038c125897d035a23743ee80cb0162091418b889100e2024441586a0849707540d086ff0496024446e8891064226b449f424b88a226b4424853481c702c4170832b042a1bfc06d80e304960c22122cb0f12fa135405883fd009e000417f83210e1e0c6449f86ad012204a43ae81a101b6038c12184d302c20a2c1224053892e09bc26a802104b218440298451135e212429a426f8fba11a212cc49704b211a2130c82b0519096601082588497095c12542598fba09642df8b0884b31f742d7837682d305a44c84233842a36020f0c3110a51075e2228f2883172c3c10a84ef04f609ba0bfc3eb0fba032a098c2e7036d022e045826c81cf365c6cc8291051e0a1c1b4836a80a708742a440378f8a00da020c63d0df2060201fc7d5038100d646e8aab12a21f92010c03f16121f0c0298b15026223f45e08ad715a20d1c01984970d5e10742ee847308d206942b0847b0ad20bf423c81eb02ca039c02783fd105625244a18091024200f4230843f004a008409481a1006a0b744ec89d70d8500d63b584670f9213ac215843d008200d2090c96b113616a2073cb09134215a44df8427064a18fc31a8121128101360da889d1a6a34f201fc053162a04c447e8f4f15b63b1c5e08f7b068e125c357841d0bba11cc2348dad1a3e06d474e8e870166102c005876b1e2a158423b847b1c6e075c0268053162a075c41589b90ae600fc146404d995a013c1fe80b10fde1a44415811908720fdc0df8d7b0a260bac0f0804905c20cac37f80290af2039c07180db01221a4c01e8c99051a250c4b5836303fe226c4a985f310e61f0448a855f03160a040bf8415009a1e4c11980b107fa013c24b80f3089213c41d342339e52223c13082590d561d4c3ab824e83c3347c0da80b3001632b408c81bf1af6144c1758691162a29bc5e0876b1e2a102c7438e9d1e9e2b6c7638ad715a23dec5878d810d62363c314889f061e07846568119037e2c3c0da80b31af636046c78629113e0c3c005851305d61a4458a8f4f15b6))) (q (ReplayFast.packedGroup 6 0x1b04401817d0ffe10ec227839901161c543c88165085213ac26a8b1511c20c8a25dc82b11710fd658881a907ea2f242d684f10c8e2c2a1fac27f105622e20e1c181101a096c257407b909a0d1c19e827f161a0a0c1a68317038615bc03d857709e216a458941c3961a142c0b7834d062e070c10b883883870d1c31b8bc9067a09fc42686310c7e2c341a68317161613c41388181095e0a0c028850b143e070c0c3863507ea0d1c13f884d050601440e182e116190fd60d083f50c7205f449d84ba8c8f09fc33387c103022f0c12d84ae8c7f18dc4268347067a2c341a6831704fe0a0c278863f10da024c0f78b128c7f0cf44268b0d069a0c5c31b84f104fe16a4589463983422c3c2eb83f48c6f21341a3827f105622e22abc557090918d650d8a17117118c65088a0d11711556115826a895b1554256462d85022c52314cb0b00c20174528855f08b909f63b3827d161d069e58a88e1034d14062808b10817b0b6c05e433787d60cdc3f7458b95322c821b0c279113d080e4a9820282bf0b8416d815e852301441b082bc809f013c14886fe807f2c3c26987db007d148603d858a8a3b20ac37544a58a3a14843a48e56846736941198d8e83f3079c0fc43738d8210a20bcc8c1117e05e41b984a487fb0d341a78890809f013c1fe86fe8c4b142c1f94171913e08746d6415f8e7a233a0abc17102ae057c590461f94c6158a167c0fd022a0b3a30ec8e11529183e1ea83f910850c86229847d064117ae4d68825127d17a66c78da48bcf106443145b79c96100c45141898df206222b8c5bb0c6113662b884d88b2316445854099813222e20dec1bd162916b653184708b4f00c431e886102411676370842a8b272c3c38c86e886732c2c36583388b2315a423c458d91c2239421b418f8526063a192cb0916161f0c2b481d313420a8c155880d0afe0c922c5c05d00be1fd44d688ae8213042408987348ac717a4234455d8d3611722abcbb7090505664578159116d14d619e85348a9306a429245419612163c3e785bb175a009229ec55f004114d623e84728a632384589452f8ba2254c4a545039056288a0c4c63d03120482280c21d0d3113e61ff868289e31204531847089bb168c13f42618902098226cc8c30505116622c847114c62882216cb13102610b2266c98f12b5131e2ab84ad8ade041a254c1050301128e34a86f109790da61b48b11161a06a4150436990aa2b6c30a836916251286366857c88df17444a988e1124e1d8a129c253061111b6338820a88c72c24585856910922c243048b0b0f86074c2bf8b091342035417e83a504fe116c406887a88bb2c2c2bf847888b7095406a877888b31244238444b80122c2a224c7dd06ad0c065308300851726cc145430193820c0221bc8db162910b6589806900de096c470849e88370d7c3128b0e882f17fc2db89a10cb210562b487c30c61103e13f8282880f02cc0da8d1e81b30fac06c41eb83d62c2a077c3e101dd0c86365899a831b1bcc0c640bd817a0c82045c01301150c961928b0a80fb2c4c4d0807c83e307c4585440589422c4a200c8dd098d0fde471890887df0ff44dd882b05790f8e10a866480e7004c039412580be04920edc31703b504ae0958b0a864f0c9c58a4343909221341e741c9935a0d0a0bcc179039107b64e781ec8067237401943bb91c6169a1d7c80916250e7e2d68b12870f20f45894385925e2c4a03ac07510150e0646f884086470c8c58a40f3834203ca01bca55006d00d601a8b1283e707cc588437791da1ec2109c2130f3d0db639c8b1484cf238c133436b91c6150200cc1450801005e00c801702410da646e88ee86cf273454a4363862e0d5a1a2c84d05850d0e4dd80b107a90d06434827f10ca035219ccb0b0d1e110a190c2b10c3901ce21f8072863f1744350431d8c3201ec2d443198e1a2a94233430988fa1532183c2ff02f50b9e4d6882b11e617f2171c343162900ee7bd820500761d1c29e42d9961e179438084cc8587120423541ed900a07b215cc95d123a136a14dc6fd02650a4602888ae85131f6c144428b909214d2143cadb098509ee42487c084f335d410f8d910c5109de06083ce84e70024585426f80be140a0d5cb1509aa1142069cb0f0fb206aa066c0cd01a6127206cc9a301b10986248847084b31a8c27f42578b661a8a045cb0f074209dc045424d91861db2124c9670d0909166c183e28417207479e42039372173c4a541f5811e22920edc17b0a16031a0e9cb0913420e320d1c1a30a1616920e4c761094906ee248847082d326ec0488637016204fc3ae41619c6e25620a7cb090b6e00920a2c3ef0d3d04866a38d49161a082c10140f38122193c09440e790561a82071c82b137222ba050c49508e1016e0ed89bc80ab0e64225804705aa0514096405396220ac410782d88093079c2878d3d113a07e41b688a11ada0f5c0e98815080d00f606080bd05b90086528895a80130d1c0298b15001200844708312804b2c244d085690951002600480250092066c5db8055009e014c0108b150cd20ff437f8091162a1b2c36686b910561ec44a1857f05be00f202acb090f9a16c42bf89a10ad2125c19c846f055501260248b090f86002424b87cd0ad226842db825508e6120423e82fd074a02840c0880d05d90126012802100a62c54004866907fa) (q (ReplayFast.packedGroup 6 0x2e43cd817d0afe01fc17e4045862e1f740d280010e1e1892017ca6309e226941a68316803f2c2c063882b010614c4022847d09022c340178087062e149402b8b1306ee02d4022847d1616020c41580c7018214c4586802f010e0c5c2928057010225f44dd8b13006e0ddc4d489b708ee120423d8175019a015c298801f16161b3406380a10afe02e458982f9127200dc4db89a904b625441c5401f8f1a1dfc3d08b0b0d9a015c58680450106021c41580c7018214c40178481003e05d40418b0d010e0c5c469401f8a16076c0bd801f032e120c0b280a10e1e15fc07d80b9096612e458982f9127200dc4dd89b71352254c1e9827f01e2037c074832b048e190c16c8a07096903ee366870f0afe189405c89bb05f1033606686250a16076c0bd84b3097211a41e98439003e065c06f80e9030612541f082ed0eba0cac09682df074e203404881a103260b4449c838b03d603ec24240b5816a11f406085310a4a02044dd8b13006e26a44db848112a6096c4a8827f0b3a159c1c5884d0d460d0c44c8469093204fc087804b03ca033412e40b5928602e4351817d016a060c156817a821f0cac38f812c81f7059418a4081927e020420040cd88fa120406082ad016a0d0c25c815b091d02d6333831d04b605f405c89428143275c3108b12810302e4351405781062c3404380450902015c07d86ab01fa2c3c040877f05ca065c10881da80af01e40378083161a021c41580450902015c3c6877b05fa065c0ed80a1021e010c51140a18152010c511405781062c34043831710560114585848100ae20ac08986f1022a19fc5118a850922134c0b981de80af02843cc877f00ae152c021850a80af045c51184d305f6065c02b40a1862e02841ab80430a1502860e38a23150a043c040859a810f020c41580c70a62000400a87ab0e1e18944dd81ed07dd0206242819700af08440ed402f8c1a26e43a086a3127e0004017834708c101165898b0b019a02d4043882b018e14c4041837704a62c342a6834d0a160c5c23880a10aee01141fe815b09aa05442178857161d011624680090e1e1d044dd89b7006e030429882ad116a0144040817d0172056c49c825b0b3a29340e0800700ae1b042f98831096612e4217848f008a059c0f182430535015e21480570966183a156c27f08de08445874253905624fc05c817d010222bc1398b0c819b0cf42a68b0c816b21342a68b0c810f14c4066884d016a021a066c0c70a622c2c58980cd139a031c41580c1055a13fc0a089bb127e02e419b40b586122c32043c0c70182094c42680870d4602d405c8b13104e20fc17c4253818e2c2c06641ed927e020405c817c819b07b452889cd1626204c551827104a60dd45288b13102609c40f6890f0d12033418d4375893a10b41ba825a86370dd42e3425396260084344882682830fac19e83d2818f276439181870106030428580c7161a050458988e10c3a112c12989bb13720fcc1e987ab0fba05141f581db1616065c06f82c70eba0bb404889131271094e0c380830a162c3458989d90e46031c30e8a9f06362384415894903a22434489825b04a60b9e15e854d0126120417641d194be298430f854d038212040e88b0a82832c340c380830a1623cc17386d9130e25dc18d82530281100604c85d28637276439186a9063606bc30f8357038d0c6e4ec88c91615050613f854d09020c6c58588730282201a063c1870106142c41580c10f421e0c5898b0d14fe2b6c56b8ad113b21c8c0c3854d09022c2c46481eb06b625244a189bb01221d7421283d301be09743ee80c6866f05f40438081066e22ba1c0c6bb062e2c32156c89508010a6e09689bb053509164af824483a31ee40f540838c8a0dec041884d07e626ec0608b13086602444b940838c8a2c4c06082ad067a19141bd81d10b7e20ac589808100fe020c4708013001a030403b889112e60e6c03d8091161e00644db89a912721ac44a88381161e1c6403f808306ba1aac3bd84cf0216044c25e438184fe096c45a88770c36297c36088131616135401b879b08520e2c41d42ad86f60fcc4dd8433012225ca0e8c18505020dec58980c103a21e4c1c0817d00ee25cc1cd8091161e1ab415641d1830a0a04322837b16262384060897301222c2c1c082df02fa15fc39588c9086603044dd801903a224e44a989130c8d191658988e101821474048837b12e5190e35c86e4805f191432188ae804f00bc013875c8c9f05144bb83d48c9312043e882ec8c8f09fc2f941b7892a06da31fc63d0df217d231cc4810a9918de1bb817c8c4f085431345898f9612fa0bcc27f02f21622145c61115b60a2a18dc48108fa21e2057cb11015e19f208ec9cf09fe04743104099813222ba181c34d06060c6a31ac1cb161118c6584856901a9154e58787010fb2154a2cec8c3122d033606689388aef124423844eb91fa2c5226fc89310361d2426f44bb82ca167221dc6b50f510fd626d81c3802e1be443141bf9626238432a419b8d0e06fa045c9a1049901ee06286fd0911000e4268347067a2c3413f863116260fd4426834704fe12ec589807b030a21341a3833d04fe18d43188b0d05060d3c5e481c3000615bc04985a9090213c4585819b14a2022c1a6834f0876268458480c512062434191837b12fe1a8221dc94911ca2384193408b8be6) (ReplayFast.packedGroup 6 0x347c12041df8b9e23e20deca510bf506665898ab5093d05be587854704d503160f289cd018a2c4458a834d069e06642ed8b0c818b07944e68b150b0e03120a9cb0b14a2054a062c0c503ca0d341a789cd064d03160628b0d037a2c3c2e881e5068e213450b89cd162a0bfc2ba8491067a0d3c5e9825d0fba2c4c0b7857b04c2077c0b2859d1616172c2af86f1018d06f60f2834f139a2c5427b822b098206f4211857a85ff02442eb8555161d07964e68b1503ca112458641e5818a07944e68b150bae2c3c27b810c83cb07942488b0c83cb2c4c4e881e5161a169458885751616234450d8a17001214843fa8309099907964e68b1503ca2c3c27b8b0d089204320f2c0c505fe079458642ff8bae15d20f2c18303ca2c444e68b15018a02444e889cf08920d5c2a683d9161606942408145021a111413b82ff060e10fc448807109122c2404283438d861f0c1dc42778d820d442af82ec83cb169458641b9848a087a083c9b90d410316589837306fe273458a80c506f20f640a2834308e61204585856306ea2c4450d89d10d4226ec1f9827716121f0c0f281071616273458a8a1d0d2e06e408984c909ee0432083c25b127208f42ad80d50da621f44438106818b273458a837306860dfc2348a1b161a25a418b87dd018a0f3a1bfc9cd162a0d3c1a68b0d064e010c12e4375939a2c540648375109a0cf4589837f05b62c321bfc37f03522c321bfc5330c6a2c2a1bac5a516190dce28e88dd1625054e2af815286c3294434d8567012e031a1a9c8f50a390d0e2488b0c867f36044404337946a1bb43af432187c20e9a18dcb0f1b060d7c18acd8b1241096612c817c81ef03dc40b8d3512490c3e0938b1285cf083468f412790262ad41d4812681e3144407840fb8486091428980cf01f50b8e737881885a339bc48042cd9cde149a15ace6d12010ace36384a4855b1b1c72c4299861e1292148c30f1cb109be6d187e084a7368c42c424d880e35e2123c4071af5002e203800a816702cc6bc4245816635ea121c0b3001507fe0ff83cc848307fc1f2420d83fe35da0f3c1e7041904660f3850e81ef046410640ef81ee03ba0b6ca5102d907c63ab86d683db1c7413741e583e22c220f1c84907ed074623e8648836323c42f541258e3a04920c9ca63052105e638283ba82db1a6c2a88813156a280a0b3c8490d49054e58587bd0ab9043e47d859e82171ae417140f18a2603c207dc89f0b2903c61b0859481d3046428740e5961e360c1af85e8819f2c3c6c084110bd1033638080630d961a3c09240c78aae2c2a05cc82b129102d627a827481430024585408787ae0912041c2e1009d01fe58489a108b501ce3d18b0a808b298c24882b4805f254c0678938803f007c5848607005e0b34301828102fa1884589402f805e1b2c585402f810601cc00f8b09175e181c3018b0b005e12cc3d5837b0702021c2b4807e805f007c58486030c0e0a0404187231616232458988e100e600bc4158609175e030413b8837137625242fe8601008a15845864045806e2c340e882e7122a0112043c7230502121c19f82b50cfe05941908453085e10ac15f86c10c91020e58988e1003e2c243018607050218840be407f81da18e45864073805e392c00f8b090c120cf42018e3700fe1e9c6d68c9703ce143c059800b0c06181c1a78087010635b46bc851305d6148c2c38a7f0f262a04539834d1e9e0a047638e9d01822c4c743840b06ee2684188852902fa01d40c3817b00e6028479480b506be0e6c04281b1104e3c5426a87a90eb214dc05c879109760d4a05ccd831b1e369444f830f1cae39b440c8ea91d7e1d943938f351e8e0f7c19a81cd10ea0f147a18f311e3a1d3475d8ea51d22224c7298e3f10b2265c3f840b58182007c58486030c0e0a0403f8a7315021e4c53f834f067a021c58989a106ee05f403a80a115ae2b444268b0f02f21e441a981650b362c2c0e585f50be6199c26a837281430d341a7818702f6161c1f18b0f0f221ab426982b3021602440018489127a22a2043c25d1626061c31b408381422c4c00f8b09069a0d3c303860306ee05f40c3817b011e16ec115807f150229cc5d78083016a05d40728b0d0482021a05ac01f1612181c301837702fa0a0414c8b0a81432c3c0418b12810f0b840154083803e2c24303860306ee05f4140837f161502061608b2114be22e203fc01f16120cf4426882b0c06181c1408baf0bfe030458988e106ee05f416f861d161a2c2c464807f12a6053c067894280ff2c242b48b131342238441585f504fe09340a98923128625241de809100af26ec3ae4045905617f45898601014622c4049881e805f007c58483470b5e1eac1bd834708c22c3200fc53101062c2c00f8b0d005e298452f80c7105601144dd8949127e02e402b8b1306ee00dc0e0817d0afe0a4c03f83a480af1f143dc81c116250116041801f161a031c02286bb0a16015c0ba815b0442123a02bc01f0106031c58680450d76213402b89d70c422c4a02bc083003e031c58680450d76142c2d68b0b14c614d40178a6114be030458980370cce015c2d4808100fe266432782df02fa056c25c80b902da24e458784cf0706096a040c03710e601fc16f817d01720be449c89a904b608445878383099d015e5898b0d14c2297c4158885117e0ab44a4893f12a2))))) (q (q (q (ReplayFast.packedGroup 6 0xe6a062c4bf023a2c3c062878f0f2602b40bc825902a512fe26484cf161e1c042d185ef09921b4c409884d097e18644db89a914be287c0e28a4f133e1662267c4cd137611241f944cd854a0a0c15e86a30c3e02b2264c5ef09b912fe2f785a3000512ee19e8448870b2c3c58587bd0d3618a41c24101825204020e2cb0f0e02071225ace3f0b6e3a42207c9ad1092103a252cd1f161601a437c825109c111b63808b0b14a21a6c3de82710ace2014241845d0dee175c49542518d2232b44ae866f1b5905ce587817304a10e662eb893e82270a4c08943418c32230445f8b0f0e022acc1cc8340862b2c3c6c0841106290d96236866d06c90d0630c88c1118620ac15e8b0f0bde0fdc2e88340893f03dc4458d351249122e23b848d08e10eb624084428217033455383ad0916042a13dc47d090209ea24ec5e1082b38dc72584030d4d0eb61bb870d0b761b0c4d08415027e1d7404883ad0afe0a04351848b8252161213dc98f04f5121e3488cad03c911fe71f85b6888f1f6c160437f894205f219bc6ab066d048631e86f902410b4615a837f05a110b666186751981022e4d0808b01350d0613f87f3030105b672588bb02d9041645a8a2b144204141a0439f9c82394c367427d9b3209f46cb406980d201ac40043198632040458a88e116250c660808b15139a0c620b6c403123d04863908120820305b410a810082db04045878b0b0f7a1a6c528880f0c5210b45898b0f042e05b408e817c870b26b4407882b0e6624fc2eb856c81e717bc07980d084670914119817086c3136c0b041998eca3df42de416d9056238c2eb82a50d62034444386d282271dbc245410186c22c24589844710262ad4415811d16161ef4528869b0c5219841c285b311c6092c1cf87350332096c0b684d50422044c1fd8101139a130423f861f0f750e16585869b0f7a18a42ba816d0b1a0e12223c361161e2c4c08e8ab516161ef434d880f0c5207f40be442387d20cd41e281cc86c30d8458544058d060a6a1a9c5d706a50ff63db87d50eaa12fa1dacc9903ce2c24348820d125219bc6d641ab83560e5e021838386f6142c22441fd8b66092c4a781fc849716cc471849c80f301ac03c824a8117022c177c8030d8509a618f827e847f09741f14129847e180c3038b1302522c5438682810f9104a6585805902522c3c38085ef162608fc2d1827f0ac2180c4d087bf0ad2091c43b85f510061b0c34783b482532c2c11f801f025209a40c3834d069e097419342698a9a120419c4129847e180c0288b13048e15a42b085ff01820b8430389a10b761b0c11e8803072e074443b89330a9a221c1e084850251091e42688470d4615342bf868f0902110a11fc23f161e1c0458989a107fa01642f785a30ad626840c0880d03a2158441985f5161508fe589823f174226842dd80e70c661054585423f9626014411f8b0b016226842dd8415027e0cac19889bb0122039a11fc58f161507a626f8e90838b179426940fd81fa22f2096ca63092e22e2093c0e90372347c106831a8213222c18d4059961620ac02c8787162626842dd81a10f7e01443e684150c7604fc0588133025a02444dd86a080530edc3498099137600a202cc1a100a22c2c2b48b1300b21e342c782690c7602c409f8133025a02444dd85830afe209435040599626268458587bf00b2025c1fe80730c061a3c2b086c30d46108a02ccb13024e016458a8f7d1e2a102c74384871c9634d41c18d1f124a100c74e822b0342014417786090f2a3b1c6d684050b762c2c2b4824700161efc03785f90c7a0bf424f810906663d3c2b0888b090207a471b854d038a161c7948447047d10162028187067212042a6834d069e097419342ef962601645858569034201442c782690c7602c409f812d05de12042a6834d069e0f0419342ef834218ec02880b1027e04b44dd813301222c4c4d08b0b0ad2158417786a0880b181c58989a10d8608f4401840480b32c4c4d085bb161615a43df8aa711c20e5c401810900b2025c1fe80730d1e1b0a084cb0b0d2a042425e44a391260b4224fc4a3161512664ce88bf10e5059e3048166891f2c4c470805882cf2b6c0b344879616002458944858122039a098c4f307fe04c2171c8bb05c50ab671f82ac88cb222c2d3820c84bf0cf412f4093812e024c1d244539116208a222c5fd119510b604b809309050e0e3298cac855b0ab41c14269934209a2211c8030115101e1408440876b025c585857f07690dbe17e836e87fb02540498268878b21d47a783c487ef26dc4d482d887331f6c3ea884e811b023409b813282cf23cc0b34343936e1192030c3990ffd017e02f806106850f9e2d08b1286cb19c4199867304150b8e48f836505c50f961af873a87af0d7c3c043cd89e613b458f405980b22c4a018c03102410ef60678d6d04f10a4671f829084d31efc2b8426384c609a40944359929220c41ac41bb890206ea0a8c14507a5003e007854702a10eee4dc865686df18c41b743b986ee2c4a0b3c99502cd0ea672083e6874f13b426584c4835f06bc586439b867a251a1c5c691045624846c58d1f04190e0e48f82e306ff1d2472943758a160d5a0f3c1e7102e34d40fc437393760f4a1a8c5d9020d0bfe4d68400833328d42a8825b0b720662135c8230f02094c130c35f067d08ae68f80f683cb) (ReplayFast.packedGroup 6 0x2c4c04f805710562c3c3588e9d02ee2c5419e834f109a09fc125825d030e00a43e0899f10562c3c358827f135226dc3de81eb0f8216a41f88bc30ace18840c084af14720dc4503843080533b1c04f8f151626102c74380570a4a392c19e84031c6e36045878411195a03a412180f7048a033c28d8523062214a43ac884d10561a440588f4f037613c4794861900a204a464c838b02d610542f1876509e61fdc78e853b0e9e0a0c75281cd1d22095c2db83df1c7e3d1c0af8047005110c63ea81c484970cf4292827f1376122c42680b1039200641f687c10be6120427886c108e21864218849500a2092a0bbc33d109a2c4c02b8525047a2c4c1a7834d02ee239419341779d8e027c78a8b1308163a7474380570a4a392c19e84031c6e36045878411195a03a41218d1f01ee0914067851b0a460c44294875910560c7c58a87bd109a1c047a78209129225444a6841d0d2a17bc039879702ee1f5469a86ef1b5a0204492884f113e29544458415097624a42f18c991c7e1d9412885b709e6058428c44d38f8217d42788098847b20ac58787010d961b343c7823d0bde107618f827f0802173430b85ac87ef1e840bc857e87e309fc0b4c1eb0b5224e42af85de81f726a458787010b460fc4199820b07ee1bcc0b483fc8113178c2db87651d22217c27940578d2232b458781a916da06bc6d68b0b1a3e03dc58980091d0e015c26988e1154e1584239841d1c6e0e1c25d8c9905ce24a471f85b71d223a74763840b001236b465680e901ee0914067889f013e158420a891b0eca3c5407d84cd062214ac3ac8f4f1d4a1d3c78e83670ca20f7c0448b0f0e0223842b08377019a20ac3de80b1003e0d2c0bc81a10d4605f40238667076e0162269c057035236b465680e91a3e03dc12280cf113e03ec5858b130012133474383111056102c0d78b6d0d222c3c7a78ec7013e3c5458a85610fba11cc20e8e37082a0fcc74e852b1376178c3ac831f054a1d942798f1d0e9e3a9474885b71c7e24a40b58c99075a091c34a856481130a542764057835236b46568d1f16162c4c0048e87105606bc0d2869101622c3c426833d0a1638dc0c284f711c22a9c0668377070e05f421189291c7e16dc74880571d3a3b1c20580091b5a32b407480f7048a033c44f841512361d9404f8f151d4a134c7a783df1d8e00246d68cad01d203dc12280cf113e105420585e30eca027c78a80fb099a0c44295875906e6016427d405786661ea4461856f011204dc02b88b689f70cd424fc2950399108e24f816b0df210d431e807d1931016604f8f151d8e00246d68cad01d203dc12280cf113e105420585e30eca03ec26683110a561d641b988e11c6e20ac3de80b1161e1c046c0801f069615f469a81a100b2014464c83b5053638fc09b85b702423a441288ea502c21d3c2728f1d09d20d9c27e86511e86108a27bc34d035a2c543ee832689e73c541b3865107be095c276c1cd066a137e29d837305e63ca226ec74f07be3c7432844d38e9e3d1c267cf1d06cd133672584030a45087e0da80f7048a087c38d84bb193205aa25fc4150ff112ee2dd8267048e01e42b244b59c6e12d223fc3371d4a1d6419885370eca0b8c3fb83ef83ba3d1c1f7446d8b9a096c4dd8bc7126e250a232c4150a52178c230c7590eca14dc3fb82e3084b3d1c203c1cd07df0f7c14a41cf9d76073a1f5c4fb1e8908161028538870b081479b43738e4e14e21b3c7271e6d0d667558ec0866f3aa429643319d523b02121c2430a290c8612185128017002c28943198a22144a171cf7b0a7d0b667bd8508852b3dec28342839efa14fa13bcf7d0a11095e7be850684972d34190408b81162c22118c57f161508be2038b14845b03dc23240798f7a01e2106c24b162507b6240827680cf019c0f6405f80be2c220ffc697066d07c60b581fe824b018c09241bd85c605b20b5c1e70419058e118822f06e904e64dc80e6808f04e4023829a81531a5407e8072811f023c054822c82a709fc2e580930c3104be198875d00a20fba080c3110a55036e0a283eb0a79031e71b847e818b26e415e40a9937626e40e480db025d027e589809f162a1c343b5409f9616294458988130ac20a8c18c80b1013e031410880a906f60de40ed8381032e0fbc21c82ec81532c2c08e82150b1a1a6c3de86290cc220ac5288813156a10dc1b389cd06b210940de8953129e0fbc30f80a8818b027c10883fa815b26b41b9409f90562c4c55a809f161e1c0458587bd0d36203c08e8a51032a18a40be823d0bae16cc39a875b03e20a942b389b713521f5a052c84d10920f6204fcb0f070a1c04589876b013e0d1c2df837b06f2118204fcb0f0e022c4c3b58101156a02c41c2882b018a027c409811d018e02b458980a4815b17bc2d184c90da602b426689bb06e6225c3f487ad08261ab412b40ad961e1c04264882b050622d44dd89b71352297c21c80ac818f0e145898b0f0e021dac08080c5013e0474409882b109a02942f785a309921b4c14188b5136e26a452f80ad02d611b2056cb0f10f221dc0b1855905b207142eb8294814b2c3c08e878f0f2602b40bc817d02a5027e41587010ed6040405883eb067a0e6c1b988e506f60de43ee83810f5a22bc45886ab068a1734052809f16161a6c06340c5870a2c4c58787010ed6040441580c50976)) (q (ReplayFast.packedGroup 6 0xa40588093013a02844dd80ad04220162050c093013e3d3c0148561161601e46568d1f01ee03a40dc8b1308163b1c78a80b11d3a392c2018e37048a0c8428d85231d0e0c442948759013a112479487dd08d20de41bd838111ca20ac1708691057a064c094808d1932049c20a85e30eca1fdc29d8283039a095c1ef8f470bfa1ea204ec4d50985024e014834f069a024c1bd82ca81270d3c1a6832680f3158405887bd00f20ee400f80cd012601e4066801f077200a4058884d069a02744dd8b1302f205f4250805103ea142c0ad800e813b01e400f83b90f7a00a458981790afe10cc3a182c905b9024e2a68b13090205e435180d102f901e6058802900f20d3c1a68029064e0dec165407980f226ec1e7837b06f20adc165804b04c501e62a6847b08ee00a458980b110561a8404882b7042a13bc27a84370d060dec1bc8381025d01661bc837b016209740ed804b01be0caa02bc1a507f500a658780290f5e2c4a014cb0f016200a458981a70ac2015c2a6848116161ef402c86db0772007c06681790d46034414040599d8e027c78a8b13081600a458781a70162015c74e8e870142392c2b084031c6e36042088cad01d2090c2a68d1f01ee0914067851b0a460c442948759161606547a7805900f2024c4dd80ad01521fa41e7837b06f211240798f29127214dc69a8435050624940ee888b04ae0c5425f4093813e00a45878b13034e158405080b100ae1534585805900f2211c5e58ec71e2a102c74e8e871c96100c71b8d81082232b407482431a3e03dc12280cf0a36148c18885290eb21ef4240882b1e9e0a9418f86a3048e15fc356868f0eee326423c809d0716216c12d83330302105425785e31412024a068c57f026a01e2049c7651e520dcc2e0408987be095a03cc4811056199c03c89bb015a1fa421c82e90d62165a03cc82b063e08dc0f788e500f10166763809f1e2a2c4c2058029161e069c74e8e870142392c2b084031c6e36042088cad01d2090c68f80f7048a033c28d8523062214a43ac8b0b1e9e18f469a866f124a36b4445889f1252016203cc9a307a1015e585834f069a00a45878b13034e1c0402b86db003e05e414080bd0dcd015e74e8d1f00ae027c7a78b130816028474384f7109a00a458781a70ac232b47638089012603442dd8129068201e2068c09f1626028402b8f4f08163a1c27b8029034e15841a7834d109a20ac6568ec70112024c09489a1068222d4461832f11ca0c9a054c9a9136e2c3c07d87d50415024e78a8e4b080638dc6c08b0f082232b4074824301ee0914067851b0a460c442948759069e0d343488c9907160b9c20a85e30eca13cc78e874f1d4a3a442db8e3f125202f46d640899e2a392c2018e371b022c3c20880e9048603dc12280cf0a36148c18885290eb2221427885a90ad232641da838b00b338fc20a808880af2c4c05084f700522c3c2b08195069e0d34426882b0e021a8404880570d5617bc3ab81a1064e23941e08949009e297c01f405790561074472832680532c3c02b882b162600a42348a630922016456b8ad10ac20b0c068837716160fdc3de80cd03d62c2c470846f07e224e42eb86a280b3027c02b802908d212445318b13081614944158e4b1b022c3c2088cad01d2090c34880b11e9e3b1c78a8b150ac20b0c71b8e871d3a2c2c68f84030f7a03dc12280cf0a36148c18885290eb2034402c884707ee024c4dd89b7015a1fa41e786b106f60de469a892501e624e421a825b03d6222c55983151b1612ec20a8c990bc60ecc12884a50eca2334720890b1d26139c0854093961e2c4c014809f00ae2c5458585610a4a02c42348a6309220b0c02c884707ee3b1c78a840b1d3a3a1c72584031c6e36042088cad01d2090c68f80f7048a033c28d8523062214a43ac87bd1e5220ac7a782a5057a0c7c12380930666326429b838b05061054054410b8ff613ca079c0b10122175c3ae86a301be061c0ed40a9839a178c2e1825680b32c3c41580d1161601644dd87e908721ac43e0405996161ef44158b0f047a02a402c40d196161ef458787010d2a17bc07e878f00e500a60148b0a80b309a445c4029961e1c045898029154e033402b8525067a0ddc5688ad70f7a213405880d11376016403586950bde03cc0fe879300a20dfa02ccb1300522c3c1bb83f71a3e042c02b85251626213419e802915ae2b4458788e1154e03444dd8e9d070e03341bb8e870162007c0bc857f02fa15f426380510666096c02c85f11271042e763809f1e2a2c4c2058e9d1d0e015c2928e4b067a100c71b8d81161e104465680e9048603dc12280cf0a36148c18885290eb200a44708aa7070e09fc4268ad715a203444dd80cd06ee1ef434880b11e9e05a40dd84f11e52042c30c8c9900a205ac18a84150bc61d943fb853b05c6073414a83df1e8e1ea447580fa81a323844158b0f0e02252420e8951129a17bc3ea8080805300a41a7834d162623941934029962620ac58786b11d3a05dc4d489b7067a213405887011a3e03443d0878f02f217bc264857f0052200c3e085a904e2267c36a818104b611b4257813f07fa0dc2068c177135226dc4dd8b150f7a0d3c1a6884d162602c4587870102be1a542f7875701a203cc03987930faa0c9c49e85d700a20454377884f04ba1284258818702fa0ec4488415f9a3e) (q (ReplayFast.packedGroup 6 0x54e58487c316260ebc1778630811314ac3a78759011101b66b68c9703f222040368b08827f2484130826e826b0e7c74841278d82181201dc4e706b21d94205852b0e9e00ea044cf1d011100ee3ac803a810f10b42f3407d84b601f202ccf151d3a102c29485e31d4a1d643b2874f00b101b615c806d010d047e4e68444822b204c52882a282273c7c1c240ad919a02b2044c385040a0222085c3bf048104263fa82fe81fb19e41b840fb88320a3a043cd6d09b6179c04340e781ce2c52079c5d913721ab417c884b0bd9039e470845681c70a540e640ad9c963a7405640d1995a1a440f8408d8a760b8c0e6808d052902de3b2889f082a178a056ce3f02da394c23f8e910806224a047c8dd011d015e3b287f70a561d3c3ac8f1d0a763cc47a48056815320b418340a18fee3d1c1ef852b0e9e1d6478e82051e620c2a04fc765125200ac04ec0c7033d025e68f81e68063220401881e4809f09dc027408f905626b4297408388060ad2039c4db19320902028c4e5039d00ae78a802a80532c4c01488dd00e601445854073962a2b6c189405180522c4c03989af10920024041828b09b220ac308803315b22b4c3de88dd065a0f9c10a809306da10dc2a680e7073a0dec1bc848112a225341c080510102038c07e878f0ede18cc2c44083801226bc58787010fb226c44248561131e20ac2a985ef09a501ce0148b1311ba023c039882b005226b4589884909aa025c26a8083050d025e019801f0106130a047cb1515b60c4a041c48507860dec1bc83c90702020a039cb0b005226b458988dd0ac200243de8b0f105614bc1ed870100e617bc3ed87d5012e2c3c38085ef0faa1f6c46e8ad30f1e023c36c4097806606543c6808f0db1024e1a6834f07920c9a039c849131e20ac4d6840f04fe134c2fa80970ade17cc0d780731006182a047cb0b00a229340e0408d8ea21372044c2e307dd01e6295891b08c101a641583ba80af0a0c02b404f84ae0732023cea500d2219a015cf1d09e500a6585802b16260dac415804700521c342b9828106ee1f243ee804e80532c4c02388e5005600244dc882b0f7a00a458a837b06f21f740ef804f0c42047c03c834f059501e6224838108d20b1c49681930d2a084416580b7005a03f40cb848280e3105402dc5290bc61d640cc405781120732027c57306f20dec4dc87bd06d621142bf818704ba142c05b8469058e064c162404796261ef4015836b008e1c34180857305020ddc01b88450afe1a3c464882b11c2080c4dc835b0b4225440c68072808f2c5401484d5098500ae0158273162500ae65680e900520b8434880b11e9e3b1c04f8f151c9620ac0158b15009e2c4c205856111c22a9c71b80470a9a100c2408b0b1a3e03dc12283211d0e0e1c10f851b0a460c4402b87750d263a74294875900b6105444f82c91b59016e58a88e1154e0e1c38687c916161ef40d38ad115ae27644eb840b10563a742f1876506e60b8c0e6829507be3d1c3fb8f290922285c50489b500a2252410689a90d4605f40a980790639015e7438e4b00562c4c2b084031c6e32b4074804f162a069c68f80f7048a0c8404f8aa70d2215342408b0b11c20e1c10f851b0a460c443de802905c220ac058804715a22b5c2058f4f1d8e3c544dd8e9d129214a402887590ac61e9424881931b5a3ca4046889f0d26015a028cb0b03d61a540c78072809f2c2c04f802901620b8402789bb0eea20ac0158b15162623840238693034e2b4438687c9067a0ddc55389a9136e0d3c1a6884d0d223d3c7638f15070e023c02886951a3e1ef458a81a715a22a9c38687c9035e01c403988c1050a016a028c07900a20b2a047c0b105c21dd468f882b162a23840238693067a0d3c1a6884d0d223d3c13f807100a20b2a03cc6950f7a2a9c38688c1050a1cd42d9857f00e6016e37681150382016a028c18503ea0a04028855f0c3213c42d440719d0e32b407480f7048a0c8458a88e10816100c71b8e4b05c206a42bc8dad00a20bac74e84230c32148c38d8a170622227c794846480b33c7410283670ca20b8c203404f867a21340158b150e1a00a41708b130f92069c4708aa715ae2b4458587bd00b20f041c3804f078223841a6884d10560b840d783170af2061402889490502056445b81c10abe09fc1498716809f238441586a1129202740488951129a1a540278081142a28140894059962602c41a7834d105600a43508091074201c41654057882a14dc2f182e30eca1fdc212402b816200a45858079012600ac014834d069e015c02c837b05950166014834f069a0b84058808f0595015e02b8b12805700ac4dd80ad079e084402c402b81622c4c2a6847b08ee00a441586a1012200ac25b837b09720de43ee826d070211a40978495027a09d2015c0b1162620ac350809111c2153423d847700520b841f983f907fe08540c582750cc613e401582bb03b20a6a02bc02905c220ac058809311c2011c205834f069a2134725809f0ac2100c71b8cad01d2347c07b824506422c2c03c81b90a36148c6c18f4f1d8e3c5474e86a11292024421a816f1e523a1c18885290eb2028402b80288143027403583b71a6a14dc4928109111610546c585e30eca1fdc7a383df066a073443f8f431e623c743a78ea51d2216dc71f83d7059236b204ec5fd0802168433385ac8127) (ReplayFast.packedGroup 6 0x392c71b815f0a36148c18882f300b23c54584807902ce3b1c2018b13161a2c2c0048e4b1c6e325c08c8d6d02be02cc68f81e704f2146c2918e870622102c6d6889f082a14ac3ac884d11c22684656801705e60f8c53981731b0201d4002863f1d3a031c2f18e910eca3a941b9874f1e3a0e14328862b1e8613f427484e51a6a01b42704061998633044708143028e19dc1c7806103822a64093407d91c22c242b489a105a6199c24c856500fa053c335858a80ff21342d240798a2e2c32038c30106ee2c244d085690f8615cc20b8037084e0e3416f828102fa197c32e857f119209fc1d18821101a0dc415184af149a0922022c6b506c1005e5868517008a2c5441580171626041c47085d51612268458a830116160c942b48573060a00dc526828106521a12024c84d10920f3a022cb0d008a145c0248b0f00af20ac26a821109862c4c1bd83790fba142c03c4049802e1ebc5894045961a005c0228b0f16160124589404590560d44589401788062c3400b851716262c2c0048e4b1c6e325c08c8d6d02be02cc68f81e704f2146c2918e8706223d3c58489a1162a13547948f151056102c0228e9d06fa0dec1bc87dd00f2024c1a785870a160f1c1e08ec70596061c0ad8027010e054c3d48070808b2c3400b8b131d3a100c28b8b0b0012392c71b8c97023235b40af80b31a3e079c13c851b0a463a1c1888f4f161215a44d08b1509aa1144261821d0b0e05c46c08dad0a9a10540028481018e0aac022805680f32c2458587c3134215a41c6854d07020b0c155857f003a04ac36180ed144101162318ec6802f2c2c5868b13002e012428b8b090ad21f0c0e98377008a01fc68f8c9716122c3428b8b1306ee15a43e181d31a6a07e40b38ec70816100c0048e4b1c6e04646b6815f0166079c13c851b0a4635d40228017009200c418d870912c2360c6c5857f1e9e0d7c4d08f291e2a18c4042872305be1a8c256863f0666220446680c7010601e47488e86810b15fc4d08e370196212c256863f06663a1c44080ac80ff181c02fc2df0195012628b8377161215a43e181d30afe084400f87cd010a00742a6834f0a160974498401d9612268424081d105fa0e94406845a802f2c2c5878b0d0a2e2c4c0228031161a145c7a78b1306ee2c2458782670e3201142bf80370f8615a469a81671d8e00744d0801f04aa18c43da87db06ca3a1c74e801680630ddc58482670e3215fc01b87c30ad2268411780e71096181c02f8a99124621dc3da87d5088d00760048b0a802f347c04384151c6e325c08c8d6d02be02cc0f382790a360a641888d811e523c5400b80c71d223a941ac876501421d4200bcd1f192e07e46b681e71aea362c5858cad0092005c37c812110c6007401888cc8093325c0fc8d6d03ce35d46c58048808b2c2402289a11625011671b8c97023235b40af80b31a3e079c13c851b008a36b444f829916122c3428b8b0b0f8615a456d8ec71e9e2f045688ad7195a3ca42018f1516260ddc00481d31c9615fc384896100fe02540a58e9d081614a469a875901aa181c361828111920efc0b780c70106178c3b287f7011a05dc75240d5992e07e42018e37023235b40af80b303ce09e428d889f05321c244b085291aea2c242b48f291e2a129c06a83650c7e118413581590bc502565868045162601fc2018e37192e04646b6815f0166347c0f382790a3636b444f82990a2e2c2c0048e4b0e1225841bb8b090f8615a40e9857f15b63b1c7a78bc115a22b5c6568f291e2a212c351828111923a7420585290eb23a1c20a85e30eca11843fb8f3f011a03f4752816f096901fe28b8b0b06ee2c243e1856903a615fc0048bc115a22b5c00f8a7d14fe12ac25380d50696021408d807f05a6052c09784810a9a0d342c381c1012a24e43ee81a5062e024421f848880ff2c245858569109a1a8c2a688c903a21204406807f07490116584804513422c4a022c045080638dc64b81191ada057c0598d1f03ce09e428d8b0d0a2e152472585230f4e06a43d28d7516122c2c3e1856915b63b1c7a78ad115ae3ca478a84a701aa0d9474e812f09022c4c31f814b081634d40fc81690e122584294809508c2178c20a8e86812b20ac53e845909e204141d58095095104be5848b0b0ad20dba022cb0d0a2e1e9c0d487a516122c2c3e1884d08d2298c0228b09161615a453e82bf058e0eac25380d5074a0bf4176814d0ef1011602289a1162501165868517035221342348a6310961e9c0648b0916161f0c2b48bc115a22b5c25584a7162623842d886a30502011435683ab08ce03b4587815d153224641c78939012204ba0bcca7d0209022674e81bd011105de7438e9082df35b468f81e71aea2c2c0f881f70f021ad40b740579e2a3ca402b416f9ada09ac3c0810b8836048202bce9100ad01264408048810f35b465680f71aea36046c58b0f192e04640598279161224841378087048103ee08c8d6d016632b407b82791aea05a449080fb03ed00166b68cad01ee35d46c58c9702161e041298005051e106412041699ada208c09f410b81ee35d464b8b091b161e04129827d021501266568c9716122334043804882bf02cc19040fd998633041df867701f9022671f85e31ca61d94449888d0111056671b8e3f05a238dc71f8e5302b1015e75287511236015a0acc4031125)))) (q (q (ReplayFast.packedGroup 6 0x2c2c34a858f0f1a161c1d6854c804b02240418ec700da2c24017830f00ae01647a78f15161e2c4c133840b0b763a1c2088c970232360412187bf000a38dc5868d35012e09141de82330a360a6420a83110a561d645858d1f0b1e00942a081f9195a08b40158f2900fe022c3ed87950f2636b40ca892906ca031c027408b805e2c3c00282170b46015c2648b0900b22c340948b13161615a441585bb13421efc16985f5116a16a4045878914c2295435681c480ff2134351854d09020ce2015cb09000a00bc02b805900da2c4c1878b0d1a3e2c2c2a08cad192e34d40fc822d1e2a020c763840b1d0e04645878411012e08cc20a8e371b02090c12283bd0a360a64188852b0eb202247a7807f1b5a24a40638e9112361d94015874f1d3a3a92044c06d161200bc02c87bf003e021a041cb09005e0164304809280ff0a5c0b1406d961e2c240178059000a085c58a8b13061e26842dd87c90a9e099c55381bf0d7e03e407583ad047608e421440598a2e2c3202bcb1300fe2c342ee8b10809f3a4429b891b0e520f7c027402f805e2c2458981151615001602c808300da001402b8b090c062c5430382810e1a1f24589408380da001404e8b1280f301e423085e30ea101fe5868009161501b602c80571626016e58a89cd15462384191405996220324036405780b2020c02b8b13054e2c2a02bc08d1612016404187bf00fe2c3404a882b013604a402b8a7d003e0b3c58585690d2a12f424181af068a13c40bc405780b62c3404d80570105016e5848059161a020c094807f011a2c3c38085ef0f26016c1dc80891615016e586809b1e522c2402c808d01060254763806b00de0ccc02d409d8b1e2c2a04dc05901062c2c589858f003e06aa04ac525068e125c0d78b0b134a1a5422140939626163c585408d80b2020c58487bf011a021c046801f0105021e5848b13010e16ec4d0809a811b2c34041808d05ee015a046c0591626024c58480830c123b1c0468f151d0e38dc6c08c9702320164587841104862c3469a8097048a033c28d807f1626112c2018e4b0a460c4420587a71b5a227c20a852b0eb217fc6568f4f1616347c74e81f90bc608b404f40938b1e2c2a046cb0900b20c3a041c5db161901fe03f808300b22c2c00f858f1625022608780cd0afe05f43518584810f2c4c4d0848e810b2c2c037806b05ae294417240838bb62c3203fcb091626268402c85bb01061efc586807f109a211c2a68481011901fe5848b0d01060214794807f16260224763808700d601bc199805700b5021e5868083010a015c03f882b16120164586808302522c4c4d085bb0f7e2c3c2c684370d62028c3ee80870ac902360e883390d861f8a02dcc970232025c1228321161201641878f151626102c74384031c9638dc58780cf0e02146c2f7852306223a747a7805b082a227c6d687950ee102263048032810f13c430c408583562c32041c517161901fe589807f16160024586407f96221524586407d90220d6203cce9d066d01d651a8828806326e458785d9105625043ec87190b260d7401880e101e501c6033817c80db19f458640618d6a042a02cc02f16162c2408a8b12807735b468f8d8104822c3c58583f5120900be5868561000900763708502800f0d54003820a802f0a4c0e04005802e00bc586800500762c4c1928481003900ee58a8b11043a10dc1bd81a2805f00bc0028b1300e22c2a018c963161d00be28b8b0c800b005c002807916263a742058403161a2c2c0048e4b1c6e325c08c8d6d02be02cc68f81e704f2146c291836d010e1c244b085291aea36046c58b0f162a12440988b090ad226843e1838d09aa32b478a8f4f1d0e10542f181fb003a120423b847b03a20aac22e86c1101a118c0b2844d08563b1c0a4844f0eca0904271802b119a027200ecb150aee15340d687dd069a0c9a002cf4f080601e45898b0d161600247258e37192e04646b6815f0166347c0f382790a36148c74383111612005c1798f1502ce102c7638059003a15dc0d48dad113e001403c8b0d16162c2400b8f4f00b200742bb81a9035e06940d687c3047e2c3c00f81f2800b001403c8b1300622c2a002cd83000a022200ecb0900f2059c7638b1311c2100c5868b0b0012392c71b8c97023235b40af80b31a3e079c13c851b0a463a1c188856913421f0c1c68017195a3c5424081d105561174360880d0afe059400e82fd0c0e04ac1df82df08aa07c4215844f031203ec20a802f00fe36b40b780c71a6a3a444828161003e00ea017c8e116121f0c2b2802f029d0166584807902ce3b1c7a7840316262c3458580091c9638dc64b81191ada057c0598d1f03ce09e428d85231d0e0c4401b85691342005c2488cad05e62b5c030807915ae2c240b38ec71e9e100c5898b0d161600247258e37192e04646b6815f0166347c0f382790a36148c74383110ad226843e1838d006e005c65682f309020744155880d0462007417e80c10f4e0efc0f58dad113e05bc20a80c71d2201f4426806d08920162036c8e1009226ec05c40618aee11cc0d481a5109a142c6d682d3113e1054030816f018e3a44036837b00b101b6743807916262c345858009192e32b40d48dad1612005c01b8ad70ad2268442682d300c205bc0638e91023235b40598d1f03ce09e444f8415034a142c0b38ec70806) (q (ReplayFast.packedGroup 6 0x50c6d680290a0235b40288d1f161623dc1e483cb06f20dec3ee8e9d16263a1c4d6840b0012014c20182c7109200cc56c84491e5220ac0108b1507921f743b4402180be20ac58988491616263c00489ad004200d40cb8059161e11a416581930059017e78a846908d61aec09686d90bfa082413d8667117e23044a8833302b21e6c64c856905ca0bec5114059905600cc56c8ad3109226b41a9880f129215fc0be851d129a131c2e481ff0101014e58a882510a62c2c01485011626002420589ad1d0e3a743ee83c911ee050c6d68d6d1a3e263c20188030a9a11a42248a631e5202643e981551e2a1da40e88c99129210d40ac40519a3e06d406089871306017c10b8053161e360402c86110c2a18243ce811b0e321d2c6568c991b5a35b458a869101ee07940688023016613545898e8702de0ef4078826f086e13041598e9d07920f0c20581e1161a052c0b681b10bc6024439b875d1b321b4409b813b027a136c349809f1d4a043c114856102c201442a6820508ee0f3479487d31e2a022a02cc0c100be085c14f8b0c80a7017c10b80530c220a7458640538182260c02f805300b21854047812907860de41bd80a0811f0ee416f405980be014c58a86151626030c4c4805880bf2c3402f833d08fa1532036c47d08d5017e4c1898900be2c5422f8b0d00da2c443098615050101b615881a9017d01ae29d808680bf2c4c20181431622182464c811b1ada36b44c1898712fa347c585840b02c601b4794882b00be0f241bc837b00d6050c5888611130603041e1837906f60282035cb0d1d3a1b642fe8e8707022c3c00484350132042419980f91e2a056202fcb0b12fa261c4c181431622046c036882b1e52058c20584031c6e347c30886090fda326465681b51ada02cc348806701a201846d6816f05220c8417582b312ee04a42a28b0f1b0201ec0478241161a00242a68e4b0cce09ec320812f06661aac251806b09b6058402f80e101f23c540498e9d1d4903e630a86130aea0cec45640a18a3a02445868421059501b60b1806d042a09941e48449161901b603683c908922c32036ce87130e046c0b1814316222c2c74e840b1c6e347c30886090fda326465681b51ada02cc348806701a201846d6816f055a178c4c1897d0f660a44201832105d60acc0368977086e088c2c382f31b02102c20181431b5a05bc6b68b111c6e347c5858b0d1a6a00242a683630076392c333830302c20284097818909ce057c0d9822701f1058e0a1801f1621057e2728751039d01465898e87081601420a5c14b1625057656d81e306d201661bb805880f7161c2858077105601ea0acce4b1c6e06d4059832105d6148c0f081e704f2227c20a85e301263a944338641018e34d40fc415389262b6c1b483dc829f0b7c464410986a61aac3568108829b132c27784c48297112c2804143828600120a4c0a50a1a0bb20a3c46f0c95050e3378b0c828304ec26883cd098904fe1ff84f5036d00a60148126826b0184585413195b602ba097c27d083617d2030cd6d1242018409f412b83b6204c2da40cf84860c842088d6d0165021e0438095019e01e2014c0e300522c42002c005161904a626a84c2800b001419e8308824f2c342b0800481171fdc04541138bc6219c3b287f701123a943ef8078813b022404e809481f3044c11480f88237038c5888029161903f60de8749123d024e0fd80fc8117022c317809281e7022c049c09301e5041615686410bc6219c3b28ea50209043e1138e9d1d4904163a7810481fb14dc11380fc8217038c588802916190416114870301f3081407c40fd8fee03e604180f881f71c0c07e407980f203ea07ec0890c5e01e47a180fb878a073207cc08901e7095c0e640ed937626b40a0408d9242127404640e381c62c32023ce87055a19047438b130bc60cc4023839281cf2494063408d8eb20232071c1a900520a8206ac35301a90386205891a81ab0da4140408d8fee0dcc04640cb8806219a037c06f1d4a178c3ac874f044e133c065408d8112023407140cb819603541798f2881ab081406a40cb8e0614ec03f81cd052a022404a80cb0c5d035603f8089093d033e7a180cb07d503363c081c3018d032e1ca8f148017093400540c788a602b61eb833f04a5028e6c18b0f06be090a050c3a903d1027e7258134813b0bcc794862e80bf100c02f40939e86024a04dcf4904ed02567a4899281273d241f4408d9e8e0b62045cf4704ed02267a38992810f3c7c79840859e3a13f2041cf4f050501fe7a782e280f33d3c282406f86220cda036c9610a5101ae166852a80cf05ac38d405f91263a4a02cc05f1629015e24d8130801f0054007404f80c6019a017c201099900ae07884cc804b347c0f84005800a009410a8b09161615a40158b15161200bc02c87bf000a085c2a787c903a60a02015ce8900ae100c7258e37192e046469a8097048a0c840158b0b0c7a347c0fc888b0e36146c2918025000a083c6d6889f0e1225845848059162a00bc3df804f0ad2021478a8f291e9e01ac037833302ce3b1c20a8e9d00f1013e5848005005e00940158b0d09222c2c34a804f069e0d341d0404f88e6158c1d6402b80562c540028215004900ae584802f00b21efc58980870a9e0ddc301801f05021c42012cb09005e0164002821700da2c4c0128b0d0bde) (ReplayFast.packedGroup 6 0x2c4c47080250772000c00f803b161626dc4d489bb1626102c74e8e870066100c72581431b5a38dc0068b0f1b0223840018069195a03a406782eb0a46078458680291ada02cc5888005004a006c1dc822b077a227c20a85e31d8e1d9411485ab003e3ca423780b1006e003c25c84b306f61f7400c89bb00522134285818702fa12844538887063a1204528815b107210bc01381750039006623486bb08720f4c246849507da0f8400387fd0a6e1e0432088671d4a1d3c07d8f151026203c4e686a3105d003e0a18b11000600cc00d83b9004a15fc5898037136e26a44dd8ec71d3a102c7438dad001a2c340148d6d11c22c3c0348cad01d202cc002822b077a227c20a85e30eca36042d584031c9638dc06782eb0a460784794846f016200e400a801900923c541a6834f0b0e1d6400787a90a6e03ec3a78ea510ce19043c0827d081229343e0403b961602e44a6895116222c3c01b857f0076005e00b86a310960d2201dcb1114be29843cd8b210faa0b7200bc0b910562c3c38c88b9080223043558117007d003e01484d5004e056c05540039626050c002803300360ee4012800d161e11bc47080b116221c64586805709aa008c021800f161600dc2bf8003137626e44d489b7002e2c340218382802f0fe400a80190c4a161c03b89730d92024402a893912a200ec2408a4d173e10bc00b879b107500ee1d380b100920fe458787c10c461f541608b210b5206440cb85690c1e05040814003961a2c2c02183831626003458780330772050c58880250afe0014058800f161a010c26a871900761b04001803b0d82003c78a801b1d8e2c4c2058e9d1d0e050c470800d161e1ecc23780411a3e01346d68b0d005235b40da80b3077a00ac0f0875905e600cc44f84150bc61d941b98d810b560ee458880250afe010c26a8491000a100c71b80b10d221c64725827d01a61e04656864110ce3a943a784cf05e201ec0488089134a0d5c4b98079035a0c1c7a1843d010a10ac274816509ca00b4039816080070034587846f11c21ecc0c08567161a12441788003012226941ab8973028e06b418386a3087a27640bf403b80362c4c0a188e1001a2c3c3d9846f161a00cc1dc8b11004a15fc002804500362c4c4708b0d0066010c24880050abe01ec01d404582fa01143458124808b010c24881810ace01ec01dc9a507b20514176400f961a010c00d80330772009458988e1028600140588b11001a2c3c4098b0b0afe0e0c01c800f028a0f441ea80a50a16171403b89730b9a044434b804f01fe18a40be400f94a2204c176800f0abe01c42e64039937629444098aa30392012406d807101b100ce002801b161a0cf41cd87dd0a85009600280b1001a2c3c031805d0bae009407682f8804b00cc78a8b0d005235b40068b0f02862c445898267193204640598d81019e2384237840b1d0e006c76380050d223a746d68e4b1c6e100c175852303c21d64012800d161e2c340c28043000a175c285805d00c6112400a82f8804b3ca40348d35195a025c0ce8487004a0ef40b781350c820ab443385e31d4a1d943a787f700d614ec27480fb09ca01143d44033806629f40068b0f02862c4458988e1161a00a46b68267193204640598d81019e102c743801b1d8e00143488e9d1b5a392c1ca85611c6e100c175852303c200e4794807500d234d46568097033a00941de816f026a190402388670eca3a94114874f0a6e1c0c04384e909ca058401d400f94a2003a01cc185161a003458784910086142c1ba844908e606b400a841f01520e62019cb1302862c44032805d07b9006e4d688f3028600145868131001a2c3c5888719003e0ee406a882b06d20a241a986e30db205f43568b0b0afe07542fb87d51092262c17f8a5f02ad00564dd89ad07e5003e2b382ec801b00340028b0d003615341a7834d05950036586800f090200cc00280b1001a00e412f400d962600145858033002a273447080510172253c41585fd0866006c285814316220ee45518813001a1eac1ec814508260bb405385670abe15fc12c814f03010036589801510260014585800d139a014421980911056006c28582e111c20e040ed81c7023e065c0ba87450b8a0e440a44051800a00cc00a80b10036142c58989bb01da18941e987ab028a04aa007cb0d02b6003a01ac82b06b500ce0a18b11002a054c5894015824e006c0a18b11003e005456d80331625006e1bd8212802b34d409380b1161a0844589840b11c23a1c006814b1056392c170813f1d8e005474e8023042a050c6d68f290a16006c58682110a16049c0588b1311c2052c41582e1027e005401182150f561f7412e81db0702012c24580350536041c32680c48037189c1cd814d07f218941ec8e37137602e42fe895500361ea402884770a99014678a84031ada002c175852303c21d6429b824d05c2135410a812702461a0c05a8b1f01de2cf417a82071932347c6a4809703f209e4063889f0c820ab40894035824e037406b813d04ea093a00ac10b024d0036586800d0022005411f400d808600d4006823e806b0c5c1ba402d96161f0c2c84021804223745894021962a008421b8587025220ac4d6850100a22c2c36c85fd02962c4c10b8b0f105626b4424803312a225345698ad9010215343dc87d504f625b4355859b0a96187c5114021962a))) (q (ReplayFast.packedGroup 6 0x67638127000a000458882c9161900165898b0d000a145c0038b0a800b2c2c0188cad1b022c340148d6d000a16ac1154005800a2c340148d6d1b5a1e0420d86b5024202b40188cad1a6a249468f400580a22c3468f8031195a03dc5888b130012392c7438005019619042b08e36800b2c3c588801300622c4c00e8d6d001236b465680e9016600ac74383bd113e05b400280011d8e01f43b28229001a002a00ec01f003900c658987af161d00065898001008d001e0008006805b000403740278002016a012c001006d008e000803280430004191401f800200c200ec0010b01006e000801c8033000431640158002006a009c001055d0046398800180022c32005cf15099e137c04e8038800b102c0804003961e360c1f240019616001402c84d500460004024801f06f6014c3ee837916260024001802900b2000458980091c96102c74380490fba014c1bd8e9d001638dc201800500423b1c0a18dad1ada006465680e901660c64175852303c2004c0c3880f0a163c5435d87591a3e004400780b6802700a40008049072e3ca474e8e871626102c20180590012392c0058e37028636b46b6800500420dec00c8cad01d202cc18c82eb0a460784029882b0d620de43ee80131d8e347c07b800f113e10542f18765044a00b464c8115004a005416385ab069e009a016ce9d081638dc6b68cad01d202cc18c82eb0a4607841128d1f0d2205bc068803d072a0052001cb0f0596000c27a80bb069e1aec23a882b05c2012c202882b018a193409c402785963602012c9a104ce15a418640159e2a01a2000c02910563a740058e37080600140108ec7028636b402c8d6d044208541118587161e3604589800908161ebc7258cad01d2015c74382eb0a46078400080530fba0de435882c70d76347c07b800f0b56227c20a85e30eca089400880271e2a0d8c794806880230b1c41580050f5e1a4465681431b5a00a402c880f0d5a112478a86cb1e5228843fb853b01d600ec0168c9902dd000674e8029044600140108221042a2c3c2c38b130f5e02c4743840b080601640048e4b001638dc0a18dad1b0232b4074805705d6148c0f08d6d01661a44011882b1d8e0fcc00a802507b20fe41ff86a10122010c002802100520854587858716261ebc1ec850d1056005415283f307fe02c41fc80251d3a3a1c205840300b20024725800b1c6e050c6d68d81195a03a402b82eb0a460784348802300263b1c6b6800102fa203c78a875900221b042a68477081a074468f87fd1e7a326407b816f0482190426d886702c2003427284e9010a08cc45d80fd0bc61d941b9803e80233c540088d6d01d202cc725840b042a3604111822109aa3a741838d1f03ae03dc1de85ab113e10542f187650fee14ec01d87811b2e1ff411a84770851010e0bd81db0096037c07a8d1f026632643f6854d05aa05bc03380d100c211dc1aa83cd1e5200f201fc4cf007d009e415800b00260014409811d02fa0a9405889bb002a018c1bc85b503b5004e02283951096100c0148d6d00aa32b407480b3030600140108ec7028636b402f8e4b1616347c2af8a5101ee09e4015889f004e004c1bc8b1310260192013c02706f609740058e9d16263a1c16580431c6e102c0f081cb161e3604794803d0fda16ac0664045880600a402a805f1c9635b465680e901660c640a18dad0ac238dc17585231e2a060c00280211d8e347c07b8279113e01141bd805306f209745898e871d3a0b2c02184151056102c0f08b0f1b023ca42f186b10eb216ac3b28068808b050c6d680291ada015465680e90166347c07b8279113e2c2c201805f1c960c642b08e3705d6148c0028023109602c40c180211d8e0fe402e8049008a00941118587161e360458986250a9a0f642d58e9d1d0e26ec1ff84770cce1434415840b03c20c7c3fe81ed06661e0418381d7007901a63fb84df007600e43c0843b01110196002839b00ba21c4285814507b1015602c8573161500e602a803900fd018e4c7815080bf052c0024003842a000c26b405d8006151202cc5010009015e06780a2809f15cc585403b9e2a1fdc71b84030c82219c006862f0076073404a804e80ab013c0e6405386fa13aa028c10b024d013e14a800304ad01260018436800f001c58a402180060082023c15d162901160018128807f000c079403d8006041201dc003013500e60018082806f11bc58a403386022c52018c8e11629009e0018326804b000c086401f8006130200ec28d1629006e54f8b1480331ebc58940179a6a039a007c1b50166039413c80690335002e2b08b0c800f049c00382c91619001e003800300162c3c06a8440800f003c47080c90016000c093801708ae2a7c58681a900120b24036846914c612442468495161e049c0718d6d000e1f6c1a14017824e1c6458782c91619003e093834d069e02f4586400b824e2c340d4800b14c611a41a6834f0179002e586800f15b60b243c287a50f2e00f415880291ada06a45688ad705b60aa410d82190346142c234848d092a1584003ce371e52000c02d8f15105623842058b0f1b0209340058e9d006232b411582790b56146c28f801700463b1c4dd89a907a63a1c1f081e1000e1ff404640178732005a007c0091619003674e840b10b9000e0028003161a02bc58980091615000e0a18b11001a) (q (ReplayFast.packedGroup 3 0x9c00940018002049c00282c916190006586800d1626002c00080091a3e06d4059832100063a1c6d6840b00223c5474e800f113e00bc2b081bd000d000e0068b130026005c65689b91b5a004441587af009e00d400d800312a225342ea801900420054009802316160e2468f804c802f2c4c0028127001a36b45858d1f003a2c3407b8025003e26ec4dc80b105c21dd40908016803f2c4c006801d004a347c07b8dad161600443d98041018e34d4492401d801a00140938d1f01ee000c6d682c91619004e09380051622083c14e8b0c801b01446b6400b9c9600265868005024e2c2c1648b1100122c4a003c4b50059) (ReplayFast.packedGroup 0 0x11626))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4004800080a000000040000000000004000824085000000020100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4004800080a000000040000000000004000824085000000020100080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004800080a000000040000000000004000824085000000020100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 84, 86, 91, 98, 101, 107, 122, 174, 205, 207, 215, 231, 234, 246] 0x4004800080a000000040000000000004000824085000000020100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
