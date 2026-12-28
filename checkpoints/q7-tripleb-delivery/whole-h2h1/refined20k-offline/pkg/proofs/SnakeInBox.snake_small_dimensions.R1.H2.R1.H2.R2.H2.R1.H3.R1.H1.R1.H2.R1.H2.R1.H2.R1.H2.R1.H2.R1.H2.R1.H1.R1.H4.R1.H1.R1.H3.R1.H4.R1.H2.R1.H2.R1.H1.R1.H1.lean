import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631c61883)) (.fork (leaf 0xe619431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x107145) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbf57723a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1111c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1121dd)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2b44688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb6565234)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x102a03) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12222408809)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xe61ac31823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x138840))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x13625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc357f23c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235462855)) (.fork (leaf 0x10716d) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba56d236)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346584d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da394668c5)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61dc39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x420740c815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca324628c3)) (.fork (leaf 0xe619c31843) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10c177) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x73066)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda19426845)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb8569236)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d877) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0xf61d439853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc8589310)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1161e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc4d82302)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x114a27)) (.fork (leaf 0x13e25c4781f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4780f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbd5732e4)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x121812)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c632c61883)) (.fork (leaf 0xd619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x18628c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10113f) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1181dd)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea15429845) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629c51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43d86d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758730c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb355f2bc)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021c43786d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc3d802fe)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c63847)) (.fork (leaf 0xde1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35462895)) (.fork (leaf 0xe21bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x20238460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc5588f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcb58f240)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e434839) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde19c2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11e88c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de39c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb956b236)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x117195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120890)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xea1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x101153) (leaf 0xb5563234)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11f88e)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1151c7)) (.fork (leaf 0xde19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x87)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x118629450))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcd593242)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13225c4a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda19416825)) (.fork (leaf 0x1622bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c728e3)) (.fork (leaf 0x16e29c4b837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1141dd)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43284d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb6d66234)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f45682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10815f) (leaf 0xc758723e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239454869)) (.fork (leaf 0x16625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbbd702de)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x10a169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2e45a895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcad8e240)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b448831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4d88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb8d6a236)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda1341680d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d638c658ab)) (.fork (leaf 0x115195) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x120810)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de3a473867)) (.fork (leaf 0x19626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xb4d62234)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0x12781e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f80e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b43584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17a2d44a835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x121892)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x17e2bc558a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1161a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39462865)) (.fork (leaf 0x13224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x106a0b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10613f) (leaf 0x6a054)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234448851)) (.fork (leaf 0xfa1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c718c7)) (.fork (leaf 0x11318d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc7d8830e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0x123816))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1101e9)) (.fork (leaf 0x16626c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xc4581300)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1a433827) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c457891) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17a2d452895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c)) (leaf 0x3783f0600bd1742d04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f460881)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb9d6c236)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d459835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde13c1780f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233c66851)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x103153) (leaf 0xb5d64234)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xc658523e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11d88a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be36c678cb)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x102145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcdd94242)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f40bd428b958a131c1b442878eae19b213fca8b04fd0a16394872d15ad0a0e77a845f1ded066e7a8819b1ea50a063b6876b02ed09fe34d878684df2b0c1288a8104a61e340a3817a84db1da43b3817684d71b144fd414d8d7a27fa09bc137029a05ea134c8371591099e09d817a84cb2b043738b5f0dc9098e0b6817a82d305a45634261941e1af4517885313ed097e562825b16560d9a12ec85913ed096e1b58ac484b30adc1504257864e0c8c0ba4255958a05ec11f8827112508de195823684a7234c0b288d684a32b0c5408786849f2afc04080de849b1d043a38238849707fc14e4249905e234a123c2a116420a6a122c8d916ee235a121c7c90f962b5a120cabf011a037a11fc89d113205ea11ec92712622b5a11dca91158508e6470823882d305a4460823991ca05ea11bc32902e908d63918b5b0e3908ce082810702f105a656388bd02d22302113cabf079e020c06d4091957e0f3c04880da84430e641cb8174843f0dc41bb8178843b3dcc7c141c1838236aa10dc1c11b5108660e08da6842f07046d2419f833e32f2108c19f1975083e0cf8cb8841b067c65b420b833e32d20d4c1a9195d08260d48cac840f06a465541f9835232a20fbc1a9194d06b60d68c9083eb06b464741f3835a32320f8c1ad191507be0d68c8883db06e461841eb837230ba0f4c1b91859079e0dc8c2a83cb06ac60741b183622ffa0f1c1b117f906ce0d98bf0837f06cc5f741a797c206fc0d38bd283c306fc5e741df957a20e20eecab705f904fe55b813e83b724bc48341d98e462d2c39041d7957e011c06d41d3897e132456481d18d221c820e3c6510ca62b5a0e2c8151386263a0e1cdc1106e370a0e0cd9f000236820dac08300f506be4b5896d02ed06b66428181190d06a66518ca5034b1a7456141a3997e33040d0c6bf1581067e65881951965039e0738c5a8017002c6358c5b0342002c0db81b918d6067c6108c311886002c6368c4b18a9068661a8aff186d067e62d8c1715f23062005c1c1034606e461981b7184a06d460a81b1180a06bc0d081a5035206b40cf800b1f023dfc5ca400b80162e8a0cfc19f176106b60d68bba835306a45e441a5834a2f620d0c1a117d106be0d78bf6834706e40db81ab036206cc6238c49186e30c46108c23183230445ff8bf10386069c0d18bd117a62f345e080f5177d070e5f0862f17b907066258c58837f06fc5de817d177d06fe0d18bc08373309c0c18c28836f06ac0da8c12835706dc0dc81ab034e068c5f18be517ba2f445e98bcd178203bc5df41b983662fca0dbc1b1180106d60da81b3035e2fd20dac1b1180506ce5f5800317d906c65fc817f17f506be0d081ab17cd06860d281a117ad06960d481a5178d06a60d681a9177106b60d681af1efe3df45c941af80162e820d6c19f175d06ae0d081a717a906860d281a1178906960d481a5176d06a60d481ab1efa3dec5c841ab80162e7a0d4c19f1759069e0d081a3178506860d281a1176906960d281a71ef63de45c741a780162e720d2c19f1755068e0d08bb3034606947bb8f75171506960058b988347067c5d341a18342068c7bc8f771719068e0058b9a83432ea40cfcabb1749002e55b8b96801300245a1800a833b00245a0800a8337002459f800a8333002459e800a832f002459a800a800f0024592800a800b00145738006832b001457280068307001457180068007001457080068003000456f80028303000456e800282ff000456d800282fb000456c800282f72af455c8ad282f32aec55b8ad082ef2ae455e8ace82eb2adc55d8acc82e72a840054171928a002a0b7c943001505b6426800682d7212c0034169908e001a0b3c845000d0596421800682c721040034161907e001a0afc80500050576401800282b7200400141598ffe000a0abc7fb001505563fc800a82a71acc00341518d62001a0a6c6ab000d052e3538006828f1a9400341418d46001a09ec615000d04ee3098006826f184400341338c1e001a098c60b000d04be30280068257180c00341278b9a001a092c5cb000d048e2e4800682431714003411f8b86001a081c5c1000d03f62df800681f316f400340f78b76001a07ac595000503be2c9800281d7001c2c88004819f001c2c78004819b001c2c68004816f001c2c58004816b001c2c480048167001c2c380048163000c2c28000815f000c2c18000815b000c2c080008157000c2bf80008153000c2be8000814f000c2bd8000814715dc00440a18ae6002204fc571001102762a780088133153400440978a96002204ac3e9001101e618d800480ef0c5c0024075862a0012039c313000901c6188800480db0b8c000406b85ba0002034c2db0001019e16c800080cb0b4c0044063859a0022030c16d0009017e0b5800480bb059c002405b82ca001202cc161000901560af80048093049c0004045824a0002021c123000100fe05b8004807b02d400240398166001201bc0b1000900ce0578004806302b4002402f81560012016c0a9000900ae0538004805301ac002402780c60012012c0330001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8765e581be83db08740f6835f1ed107b60f68f70843b08741ad835f1ecd0d6e0f68f6e85830b0479483671e3d0b061608f3286af0d5c79383671e390d5e1608f308437086c1b58eaa84370ad475c421984320dac7544219856a3ada10bc21706d63a9210bc2b51d65070e10b82190386373210cc37f1bb5085e1bd8de8841f083c10b81c31b95085e1bf8dd8841f0dec6f3420d841a083c0e18dc8841f0dfc6eb420d86f63792103c207041a070c6e3420d86fe3752103c37b1bc507060e082070736363a103c3811b3907e610d81f9073636320fcc3811b3507c610c81f10736362a0f8c3811b31079e10b81e7073636220f3c3811b2d078e0f1820f0182326c10341e38346331a0f0c1e1041a07e40f88c9883c3068c66241bf83ce0d5c1ad81e3037e07841c14481808e2afa23fce911d1e11fc74783d11d2111fe48d8ac687af0f3c56383d7118111ee0bf85dd0bb10df60bf85e10bb10d3e393834e83a706040e942e580020bbc1fa82e4825306040c2814f02510b0e1b482c2833312dc0cc846106fa137a23cc90916a2243a23bc29916220a72239cacb0a222c8428540b9830602e2238c50f1595119e2838aca88a71444565444988922b22228c78f1585113e3c58ac2889b1e34561444b8f122b0a223c6ef15810ec61d88ac6888b00044034443833228fa220c9b3159110fe4dd8ac8887b26d4564443b800a213a21cc9b1159110de4dc8ac8886b222c562419d833a159a06fc0df157d109e0c18616884b230c5634423917e2b1a04dc6011576026a20ec00105c910664608ac6882f223c56243ef830204a21d7c3af158d0ece1d98ac6876b0ed456343b987722b1a0cbc19707dd05f60ca86b480f705fc03d40d981b22afa071c0e3157d036e06d8abe81bb037455f40e181c22afa01ac17d00690c860028320882b112c564441388a62b221fec45115910fee2278ac880df000c03742d5830219b2003c00705a90d961b28ac487db1bac56043eb8dda2b021f4c6e715810f9e0ce8aa286db0db4562436386c62b12004c00915510f865268aca87bb295456543d394a22b2a1e6ca4f15950ea62848aca83e705fc2ec41e9801215e20d9c46108ce2b52060c1f3018231e463d8c7118de312c55f810d18b6317c62781b3186a188c61b40c183d2316c1d48abf1896313c0d98c35018230da16cce6505b2399a1e4c90716f6242a1dbccf30e5e33d20e8c72703a1050611a81410e5605ea1d6c8f911fe2b5a1c1c38317bd07a60f48c6286c30d847a343ab86c23d121d4c1e918c90d6e1ad8c0a86af0d5c60d43a39e423c8c1d184cf15910e9e1158b07045d0e9626584b715a90e8e7908a291e450e8609c806104590de670a83791c2d0e7e6a2879d1a8d0e7673288e71ccd0e6e6c283691b050e5670a889f1c2d0e463c38ac2871b2afc06d8afb01b10d161a48ae906890e2e47188df15ad0e2655f80e315d2037a1c3cac30bfe09421c2c6c30d8e05da1b4c7f11585085610a821302e907ae2ff863c83cb1a6c38c41b98786239c56341b78b6e16e40d6c369158906ae36a86d702ed06a62268ac8833f05f42ce40e78da21b2c0bb40cb8d062b02005c385070e067c0d481b1194206b40f581e5001606ac0db81b9190231bc6418c351896039c61a8c6f180e032c55f40e7981e308c0738c3718e218a460c40e79862307c6178c4518aa039c63341e583ca30fc6258c5283d7312c0f58c5518d2002c64143878346332a1c2ccdd199907d60d18cc8836307d41c281e918d206c40f58c56870b31fc0f48c6318b631f46388b0118dd07a60d88c4b18a506ce0d38c3a8363069c0f28c40834f07a41c28387036206cc1c181a6870f0d6c606438586ae30721c1cbdd0b722f6a1c0cd91000e364a1bfcdcf000a37421bdcddd10da377a1b5cea1126a3a7a1b3cac11e2e285478c43619e860c4c7a0435f9ec606747b241ed9ed600247b641eb83ca31140f68357036e30820f2c1eb06be0d6c0f2435f86ae307a1adcc07157e023c60441c386b6370c6e081c3061a2b221adcac51b8220d46e14359959609b45264357982e180460c435594aa2b2a1a9cacb14c61d545294351902e23121a7c6910e3d0d360b3816113110d2e4fd8b8113e90cfe77a84651ded049e38e8141024e05ea19dc98f16e626420a0c71902821c7219bc395071605e2197c7eb0d2a1c62196c9f516ca27f218fc50d15950c763f2863c86372b1410f81790096097a18ccacb14fa257c526431792aa255c0bb43158dd22b02189ca650a4e2b2a188c49309362b52187c23302f20104072430b88b611740bc417382e2055c0b98ad6860b030c0628174860710442078174813b001404e809906410bfe56388c116e6230a17ec641025e18f217bcac900aa018422742f1843e0d0a175c8bd158d0ba677a89c71ded0b8e47e890102f50b86504885713e90b7e71d88af1c790b7642a817685b71e943cf8ad685b323d4477817a85af0d9c56242d399f2343a168c8db169a2352167c8c5158d0b3646d8b4f11b10b1e41588d8858b059c0bd41d38cee19b2098c4c703a504ae09581310c850b0679581991e590afe4998244857b38dc72642b59d5a065c75742b3945e27fa156cf4d05590ac6599850e855f1e44561419b83363d5a156c19b1ea90aae4db8ac8854b190c5a38644852f2b1425f83688527)) (q (ReplayFast.packedGroup 6 0xeaa229cacb08a61044240830288a72b2c292847108a6080c110448184421372186c835061a2b120f7c1a703de05b462d447f8a4a0ec21d5c9370c42241a1d1c47f0949085e240847f042d0ad623f82b4841b0e8c1d541e7823e079a105c11f041906fe1d181bf04163592107c11f041d121e08f848683630e8c0d840c1874603020d1c1bf0746068a1c1c1bf0746082c6af41f7874606fc0fb41ef874606fc0f741a7874606fc0d342118016084210ec21d07050b0610e82c086af08741ab436b843a0daa255c481095512a624084a8843311fc10c421b88fe3a3410d45d389023b122e8c4811d8d173e0c2818902e917360c8819302e9172e2d4819715a917262118b6f0831171e03b81788b8b00ec06d45c386ee01041a345c1958e023429a83ae8b7f2b2c3b28a8107c116f60658681045d16ee77a858b1ded16d60df83a303ee0edc16945ad92a60f722d4c37306ea2b522d3c21f060e0db22d2c08d011e0baa2d0c9171211167e2d4859f033d16560cd839b055a16522cec52303fe08b22cdc44b16ce0e422b8c7e30ec615c22ccc9c708de2b222cbc08d157d164e407898a80170e8c66685930015120675d840d1d790e8e64980cb192908761d18ac5145e3c8a0dfc1bf090208722cacf6103d9164e0d880c0884b109456345918c3617e40f9458f805a00ac06f458d897e123a0b5c4bf0891058e0b1816b11b1162e4e989d102f516261e884788b0f05dc07385858c3e16c40cf416d98e2043463741238c36187c0bb40fd92a6295a07ac0fd024618fa077c0f501de18f207cc64301f218f20b3c16702d9160e260848e8b03283c0a6429b83160adc14d441d861210722bfc64d0c962b5a2bec79d000d15ee393868f0e450766393868f03b115e6393817a8aef17fc46945758d0226522b9cd450f4e351a2b8c5f90721069e62581a68adf10a41fe456d9c3e15ae6f98e088ad33bd44e98ef68acf037c01380da827b04f456142d184720b4412288290bea05ea0d4cac903522cac1fe456591ca17d446b45639da63ba22b0c7a902f5156668d8d228aa3148c2894547870a151a2a7cd450f52351a171ce6505c6399a2a6c11502f1051e22681470721152e0fd81fd02e904f62fb88d7027a1132092c4590249151e33782d48a872a042ff8387028e11322a0cc7118de14fe089811902f114f616a81768a3b3974739411f9b5a0bec6d740f7823e03dc31f431595820c5428e45158a2a14e611c88d68a2b2d3c2fb851482430fa409083ea8a670e144fa431596a60c52298ced71dda3c02297c1b902f114b60d9817888af28b4004412588ae2b52081c103024a18fa295c79902f5145e28b8ac88a4f348c69c451d87da0684123416d82da2362133c5ff11ae094c13386428a2f115c25c83fc8a2324ec2884515847205ec41388da8a2317fc2db863c8a1f2b0c347879708a114360a9814b08a1109611c817b10261092285cacb03fe142629283a88a0f17ec0f945038da60a6227ec2a7048d13ee561869b0bfe2a2c1c842fb90360bec56344f38f8613be35c87bc886b047408d8ad4882f2884396871c824f10d420b8163024d10364b78acb081a259456444ed829e0fba1a1c34316520d1a275c6c103a5130e5638819098513a64a7895102ed139e3e186c50f7913964e189c502f5138e2f7847a89c31b1450589fe89bf0bb420e44dd95961494102831e89b72b1c292808507611366205840902e9135e5658a6112a60f320c7c03b031e00d226ac61903e5134e55f804707a2245c06d808d158d13464ad895d02ed13264158444898b21ac48343d192360f4456344c3958e245c17544bd957e038c57980dc8977022406f44b79d9e3b9210bcec11d2a085a25ace6b1cfd12ce7208e5a87cb390472a43df9c3638ba1c0cdef1c09081e6f78e0a83cf079c103437f9a96357a1bdcd4b1ac90d9e68f8d3486c3347c69d435f99a633aa0d1c1a319c90d6e6698ce48417082c1c08d4c8417082c1bf8d368417082c1bd8d208417082c1b38d10841707dc1058cfa83ef068c0fb8ce6836b05fc00982210369068e0f781a319a90c0649f83de850f1b244a881810d2e19e414342cb95361f420a1c2cb028502961f280a483c3134c18041a7834e317c0f0835f18ed07be0d381ef06b63182160c2c106c10e0e1c1836089633bc478344af9de63c12256cef11e0912ae7648edc89533b2476d44a59d16086a251ce611cf1127e7318e76893b398473b44999c6e393a24ace111c4d12467098e268917384c7144487838637ea0e0cd6b038112166b681c08907350c6ac42119a2e34aa005c00b1a0d069e10881a71879084661c8c5083db3d6c0f642099eb207b20facf5b1ebd078e7ac8f5e81830304677400b8182002c67841b183c6335a060c48303ea084410480c10362327a241c1e319b50eae0f18cd883db3d740f6419b9e9e066a1b0cf3d06c10e6e79c83aa85833c5416043839e260b021abcf1106ad0dae787835684373a7410d42199d36086215ace99056a0dac75342b5856a3ad20e1cdbd0385083e6dd820e841b36dc10642079b66081a0e0cd7f038107e66bd81f883e335dc0f841e79ae6079a1c0cd3306ff34741bdcd0d06cf33dc105cce303ef068c66841ef98ea07820d1c35f0346082c0fb8c9718e607ba0d1c1a319850d7e62e835b987231320dfcbcd037d) (ReplayFast.packedGroup 6 0x38ca39fc71f1a291cee38f8d128e7338ac71a42ab95921a444e282aa8a571e5c29545958e4a0b042ca458b8dd6060c2c546ed9aa2346c1b3437b8dda0bf6530808d158d049e2db82fd024d0d1e1bd81f085cf05e410f82e7068d1cde09a86ee89cf1f8c3a784e680f30c8c1a14029807a00a403c4733843e0d0a398c8190da912d66ff84b51c011c967a485ad1e95182669f860884fb06942d689af035109e613e827902f11c7e68482011a151bf67748e6f0df91c6e1888eec8e33217c43281768c1f0f3c30747179386264a38ac6bd13f50dfe1bf81e685e305e402082f088af24e422b4713888a05da1b1cac5098e0c941b1471183de1c3e61a8623186d1c363098e0c8a630864298470b8eae1d640bb4709843e09cc2d446d5958e245c1674437811e0234211412989b204a216ac6d505a90aae1558b77086d13ee56187eb09f50cde70a83371c2d1c1e0f88d4f1ac51bf615a8ed28df31be41f041f19ade07c20f3cd6f03cd07e66b781f8890b35bc24241c19ade070237ccb6b07b91bd618983dc8de70f3c563468583fe1a1231dca2f0c751bc649989068cdb255c33645599aa618241cf85588ddf14d411446ed8626298c11446eb88da16640bc466b8b5e19aa250c4a1092e0cea374ce15114a385a2f7c5990bdd1976090865d07d514463f585108883147c0ce4439959210e45c18440847b08f41f64425816e033c21246e78f821f1c56b46e58b5e1cac38e423d8e521cb411e46e3800a05ea370c75b090117be23685ee8d3f00c4330405980b2104a122c2390d3e17dc12246b78b6207920b5c16b159114f605480ad0d6e19dc34a853c8d931b2456146c190d61b0236fc859122e11e2369c6d30d090db6562836d15da06b236eca03143a27fa36dc36905391b5e1b487e104951b2600086c904da1a3436046c995021b2407e46cd957e041433046c9872e298456345a190b21682360c61f0d391afe06980d1068d11d6267847513f51aee43181da8d6b282c56044ab9596254c33a40c1895603043598ce88183030468046b399e633d458b8ce08a7b134429e46b193122e0c4c5464f8c9e19540bd46af8bfe03e2252cac10f861292284cacb04421422356c9fd16c627ca355cac712361062354c623120d11361b4844c8d4f28bc0a646a5860a0a62351ca270af21af439246a1811a08a234fc23902f620a446d41e58fd6079234ec933120d1a5e6a282791a8d1a36434886b04d91a1e513814c8d0b0a6457e829e8ceb29842544533941614ca241c4831a7a34ba2e8c86b13e90a8e0ff82a289532b2c1e68b6d07b9086e09a8128841f086c107420b843612a20f8c1f1041512ae0608d02841f174425541c38ba23b6208fc20f023e070c6fe464d841e37e2309c20f1bed133e2678a27159116b65488ac2899f133c51b8ac48a870c5c33a441d802a1072281c0af0c9913562d68aca8813150c56144078d9e140a195c7590bbe13520c7c32b031d06d600681b4867f1024309430d9dea3bdc19f830c830f101c0c345c98b922b1a2edc7530bb617c40f945718ae22b0a0eec2fb03b90d7e106835e8d070da43f18246897712ec55f459b8b362b0a33fc86b10d205da33dca8107a5031e063807a8cf3298456542199d0e0862029c5fb048900d602980348ceb05dc07386950ea219b2070cabf00760382338cacb10d606be0d783e0883b136420e466f9502235a336c67905a919ae395871e87cf29b41f34473951611cc5644667835e199a334c1ff0455199e53387550bf119961ff840102e911ce5488a8108e60fcc56540c9818e03240ba4663862e0cb21d1c3a309510e4e1748ac8871f0e3c1c98ad4878f0f1c1ce8ac6805700ac017822a8cc32afc04383888ba739bc15ac5d31d060ad201cc9cb1ded00de01b803f045500c60188039045515e639585788cbf1d8c3b081768cbb05440bd43c79cca0f1c733401f8042007c2a08abe8cb7218c49b89068ca729ac1f343939c2a0e4c70b465192320e2a326c317101e11121c7ce17071e385225ace151662385a10bc4b5042d0b7642d82dc8c8f24dc31e4645958617dc3d4844d16b2113a320c17710d2241a31dc0e713e518e60928111022e0c2a03cc07902f118ce1148033045918c65618d2f073e34e46a741ef957e312c0f7453186d6174429841978b52065a039c44900e60ff2317c67d131518a6393868f0e41186650e8a2d0715185e56180f9028e099a13fc27f1585094656185fd0ed2094230ac5fd03e5184e1cb861185da0c8c20e43d983260034195803b07b1183e01d83408c1b042408581b30465182e31085728c1335546978d388ae724cc1e443d982ea0c1401a43cb8ae6153c0bd430d88d62b52134c30d04d10bc624b82f0817702ec05e81748623174476b419789260c4426e83cb07b2065a303cb27076911b623689c7159113b6313862502ed061e0c384ec8c0b032c4c446038eca17e65408a56887f1f8c1c8443d959210fc5ad843c811f023c55f45ef8b16000c0bc45ed8eb6299c52b45eb931a2d544c942f1864a0bc22f4c13504510a0648384c510d20a022c0c8590b01179e41788310825179602081788bc3215422240078212001a2eec6b907d5176630d85068baf08a402d822a8bab0bcc1a444dd8212042c56a4145825a05141f744a595821a0450583e889031f9427943ab90c6))) (q (q (ReplayFast.packedGroup 6 0x1884235cacb0502135a232c46b08ca2b5222ac31915910f8e5658ac315021d941e98621126617fc33788ab122227b42df41d58e5e075213dc9330c420f2213bc27b04ee05e21b1c303091d0cf620183de860314dc0a4846908a900e601c8ef480d301a455f428b8bfe08e44148a8b11b903de3d3844a81eb03dc07a83ec83c319f4051898883bb167c0bb40a38296054c225406985160da431082fb098e0c9419e840d00d2100c1fc8ac90ebe24cc561871f151617fc19c82bf11a609a4416836300ea0dcc0518101060203e41f184e503c217ac45981dc867b1884499828b06d22b0c2ff855f08820c9430184c71216241c1e881ff10d621a432f818b056e0a2415c8617091e190c545833d09262b2406e83df08690a2e14580691676104440d43398b72015c31e428b864a1b1441189331586157c3f1862105f6131c483890b123217fc0c588130546123c07c816513c221a44f4886b06722ca439c865f05161ef413487c1059a0e2c11c89c9104920b613488330359209645582390cfa2622411c0570b72188456189331039110624d84408013282c33f89e90cee048437387e9001120861af83b70f45207e33b898a903b1f8c0f5481b83161e72409c55f017e204a40acac9029211740d446039586254c53086029027062c15b82a29023353c0fc46e38f4e1b8c13c41c386d639147808e5903851f765618a8b0fb91fe630987f890131c44404479d860a0a8a157c79d055d202e7118498872b0e546f5480986be1e8a403c819110101f603e8388900b17fc46b47af958a38041bc87ae8fdb24c454487ed0011191e2db864687970f2c001874283db1a3c0be419b833607b2401c85913ed200631180bf0a210cd656187e10e9e0cd23cbc14502f1143e3268e0c827704ec152433595861a3c3cb850e86630cd4198838c84132d3c15741e383c6082221ccac90d3610e2287c2af169e143a318c6310efd1ffe638864f18dd109e2f185f7084d1ff659c83a88993255426447fb834e0d6a3fcce0d0fef388c39f47f59ca20f923dfc7bf1c891fc609185108fdf1494046822a8ce731c421a8c6e87bf14dc1ef42d592ae1d84339868b05a9070e7378eed056a070a21ccac9151620cc21c473d809601ba39cca890e79079e68d8d2f03cd1c264998621121509c638482710b511bf637e8efc8e3b021c11845ef9dea17bc77b40fd950203f2113c33f044e05d22fcc68d0bf114f62d5871c890f0c1455f41298426004c09443d981621d9c29e421b87ee07ec10d41c18022003c1ec411f8382047a242c485090d07d60e084868337066c0fa41e38336078a24cc73909311f9e39c8e4a8e7f1ce472440c181821cfa0fccd6903f11cee67f873a832f126c0cb45878cfe161a05ec0bd1581109607584248ea3188437045038156140a20ec01108391b2e3a886ca88af1fcc22b44758d6a11d234cc76112a21a64275413f819604fa0efc26903bd09fe56187630bfa1f8413f47dd8d320e0a3ecc2050f6f0204114443f98e231bc3db854087072b0c2ff843e812739cc7288e5c80ff024c03f41e78706079a1a3cd4f068d10ee7288e5883e308e4272843b02f506fe0df81f08faf245c499890a8ccb148c33283a88edb24cc3b6436185a60d823afc0cd0ebd1f5648b8859121d1f4e499812312151f462fd82a4887720a440b843a8f9f2b0c54585ff0fd61a6c2cd47419c421d023e3c6250cfd1efe6f987ae8e9b1b3c3a6479998e231bc3cc85408f7721ac43485428f73244c494890e8f6f001432747b390c61e823d8c1c31dd91c966f58ac51c020de416746e99c2a385c37487248f5f38243cf47ad922e21644844115822a18e23d5cd6703f11bae77a86eb1ded1e960d5831713f51e8e67e873a8f4327dc5c289f28bab0dc42ea46759596254c33a45df8bbe1e3a3cfce1f0e811e6e043821e8b43188c2d04799832a193a2f8c5f108f507be0d880c10e7e34a43048d2503de0d6c1694795840608140ba4791922e11e23c7c7530b210c861b883208f1b0b4c69242eb930e260c175478b85a60d9a3c4cdf51c111e1e70f87411c891e163a1800507951bb669286ec8b2b0c4479b85948ddb34bc3188d390dd91e0e72c85d28f03298452b477f9ac607c23bec2d31a4a34e203fc07f00f507962dc81e48b2b3bb4780836b0b2915b62b687408aa319942a847798fc20762276cef50b163bda0c7c4ed0d7502f6393867d07d9013e02780bd031d1536087854c88830f542204777859e0f923b6c91710b224422f6c177065717ec195451992be29f42f643df8a3211c2167c38107bd0596311865a82c305940b082ce8ed71d443a981768ebf02cc11c85f5057d111e142844681a7034c06883408ebb04d41f7414183a205ec2d581408e9b1f843de474b86d20a7a3a4c94b09c115b67008ac51bd60de42b646cb8d961a5433644c9901e13223a3c3570b291cf649e80088e2f205c38b47358e6a1cf40bd47458b6205da3a1cd4504f2351a197c5b7065d1c96450817a8e3f20cc49d839b8bfe2a2c46942ad87360ab2387c933121907be38781ee8b6b1c7c38785b487bf38ac1ef41bf8e1e1c7c0df44999c56126215ece2b0579068e38781a287071c3c38f838283ef1c3c0fb41a78e1e069a169c71f05a5084638f821080171c7c0058d171a59066e392819a855b1c9415647419c56) (ReplayFast.packedGroup 6 0xea41cb8305157d081632f8ac2826b04d456288630c461a7209ac60b157e01ac563828d05f20f3c09a8ac10c461b8209ac535011a170411485d7006e087c215834481a32b1c29483c5075d01ae0358abe813f16b4540847080d701ac3118933120e21ac434865f158501ae3118933120e21a44358623051a1284560806b030205dc2f685fb06fa0a42035c06b09ce2b0a035c0c5018605d4311828d052a0a243068ac50f5a128409a8b290e12246c25382050a4601ac238842b0a4624cc2e1828d0c4616743198229011e034435f850705ce01a432083a100aa027c3ee83fa8523148c2f441358942188c3d68ac10c1a2b14384891b0c4602fc49982810186031414a8291051a1f942918135081208ea09ac5510d920c1409a86928943188c56589330502135a195c7e506550a263118289159624cc14084d686570a143904289817e0a54148860d158a0a3406280c30512188c291832b018a0a4414686230f5a2b04291860d158a24cc3848907123621ac43484a1030217b43a581350c5e1d72250c295033a02fc49980c3018a0a3431181750d92019c238851909410cae1d485a10656246c384432b86561ccc0ce8513026a1e7400082ef12661b04250473395821a4c114817505de034a349c3ef0ea21d2c317c22d045201540688732894316b4250853b15860e0c56487e30bfe1a4c28645198e161202195c60d158a188c499832b0a321b04564864105ca0604182460d90c618ba0cfc86b033d1376306846308d213720afc15f08f11d2e09a80170f2a148c319472b8042008c5628325043e0c1c25f836c846b16ac39582348e731ce43a5859a8a57245c3e944278a5608e4213817a908f2a2c56148458bee239446e4035818a00ec01a42498bfe2a2c12448438cb61eb47008deb0e1921062ff89330fc61884321471382ee20ac389483f862e13823fec9530ff920f616c80030a5d209e11c88270e9120e62d68a81056120de0bd852b0f4e07fc3f74835811a1fa23feca63079906e60dc83ae8c7b2b0c1368a810c2d169e2d381788567218c159460386d2180c31e47f5856a1fd473840ef8bfe03ba1eec08d04520dec29283dc86a72b2c4a983528f032a043c044c990c2132218fcacb0ffa0c7a3c0c9530f011ea636786e68e631af437345b58b6a2b02355c6ab05f60d0238ac0cf019a1ffa2a7c54f1585199606081b1199915165648ac3151e15122a3c0ad0a8d00d60088034840b19945654085840a02122cbca2f0e29054e3e185968297052c0a9433d867a2b2a1efc3df1595119e3988ac685632b2c158846685cb0c8c17242099586082422847178e2e2b1a371c7a90dc504a600781288a5f14bc732482190422b02418c04701b520b62bc82348c7318e45634577951615da414c377068520960ca82d8904729a45358ad6903f133c4fd481b81960992149ca0b05251d1e77e8f350e8d187617d83b08a5f399c1e3852e863b16c430e831c8d5b15e41f6468b806e0c3a31cc2ed0761045631c8115021e0c2a2a3c68b0a8d1926512894b0d5918be3108937120d16fe5058ac0821b18f4086864885af2b2c16b8b870b7d0b9618482e484c718bc1318992900b2824196405980b21122350c52503fe1a823f4c1ff0a4a175a373c94b0dcd1f6e3b4859089c708cc30684e28f830e7471e44eb959213ac0bc479b957e010408380dc8e9324bc166427584ea08aa2cbc597045109264998248807f05e410f830706d900ce019803e8e732b0c3f1859a8e3f21ac33f8317103d1bb6045803707751b9e51389fa8c0f19fc23c40358b9e00d21d9cac70c0e0eca01fcac7007e181c37345599a462b0c69f855888732b2451984388dcf00fc01983b288f7282c4fa440995861f8c204412f825e11ea042c00d0442021403d46999266201233dc3b7158107f60fe84768ca72b2c2af850a85a7246432941bf8e22083467487a306b60b4c3768d1b037e34ba302c933047708ec56185ff0a1917ae13484488aa71a5c21f4539828e14e2004c325001113ae18584e3860e104a1f1c08101c5002600483e280ff05d43ca80bb00fd131e129852a8013157c00444a1868a01a411683a7091f04e43cd400980120fe4263818b092e123a235c62109cd1106499850c80130024310893308d50b1615e849c8013002455f42718aa61102034c37106ee09c2029c7950a110026310893312162464034840d08062b243af800902fe17ec0298303115222ac0278a0b0bd60a4c07c89bf0fd219ea004c6c50c4224cc485890700d2100c564875f12260022034c55f00d10026505800880d31884499890b120e01a41628ac2801324cc4a5867f0cee0cec4e189bf138219742728009150a1b9a162c6990bfe0afc456867f0ec61642034cac314161884499890b120e1f8c2ff80690ec6141c2718813115a22d445c80f913da236431782c50bd501a64998621120e2b24034890b04f60f442e1818b0bfe1f8c26389330c42123c33f881313da03e43b08677094213ac345871f0a1b03e4133422f8c0a08ba0a9c1530412143238fc58b04f909de3e1868107d509c613b82708e2f29a447187308caf31c432b8c6e8cfb1cac1f6467b81f20afc3ed838a87072b0c32f83828cdf051418381788c0717fc561429389ca264438b82928b3f19fc3a442d795961d9433d404d809a0b5a034c93300d2)) (q (ReplayFast.packedGroup 6 0x298c07e46ef8c661ba656383cf01061afa2a4c50f0cd512d66f984b486c31e341b0414382861522372c777042d12d62e284b48dc3286c50289f68db30de43fc43b9958e0be429083b88d7f2b1c17c852107611ace0248d5a8d470f444874693856a3b4a335c3790fed11fe046847e8ccb046455f465b90da0f444844659828a346c2ac45a79be6169a2bbc6b90ef1105649d8576840f37d410343fb9592105459c83fa8c9b1f8c357429d85422c4c14e464b9dea273c77b46478dd20de4562463986be0e84667460399c2180a2f5c67b0f1512d63fb85eb096a3822319c03502e918be3cf83470ad5144e1b885128c271f9435c814087c70f8c55f435f86be1e8c39d86b304d510161b085a10c090ad615a883d1cdd05ae202830902d518461898466867324cc19c427784ee2b021d6c3ad0af1183e135878a8c1724bc483417d87fe05f2302cd2f0f15069e0d387a30e761acc3fd4603890a33a439d83a1199e1fea2f6cac1199a0edc404437d84220df228cc5710b0a120c0a2851889c7138c56445eb9c4a1cfa2ecce250fcd12667128498852b193414a45c58c9a383a2dac6130529169e3098e0e83f335440fc45a19aa21dfa2c6c6651a4d161e3328d288017199400540c18182349a2c2c0c11a5115c6060800a86cf16d41b345518b6a34921afc71106bd0836388820c834f069c1af440988122b2a2a3c7190e250abe1578aca8a5f03ac4134327856e180a01ac327006914b605885468a531be4565437d89060df2132c7710ede099228cc7ab023d0df61be811e8a171b3c0b04485834e0832235cac3199a06c4060800b08d6346c6938483090a15643888820828b2b0c697839f028911ae560846b0a15144e17a83448a1733340d880c11ab607d428587111041142e0058d290905141e2d586a289df0084011801d0b5a2a2c27544e798e2196463740858026021226dca330dca07440bd44d78466035c2eb44cb85f2183a030c0610459128656582210a150fa602383e8892317fc49988d28917023437744558abe100c28943818f3e1d0425a838087b702342eb41e987b6132c0f443f587ea2b1a221cac707ea1e52220c6f30c710e1e56187eb0d2a0e1a20cc9330295103655f808d079e1712204ca8104da0f82200c6e516b219aa1ffc7a715850fde7008ac506f212521fac3cf00d90f3639a8722878b1b444358584874333841db821286fb15643d543658e1613ca1adc6cf144e27fa1a6c8250a5d0b2e563839909b50abe29183f308e10a562458491096a3832146c695070509ae388835a845f29dc3c9421399d21e8a0f5c08d04561fbc37a40758fc213ba014c029046601d41d741df957e043406f41ab8f76198a0b1c8630cfe2b140c0833f02e904d6192813481df02ac3f58587126603ba0b0ca2f0f65051669e8d52825f0c5c23d411d8fbe1fcc56b411b90b2201207bcac915962afc06280c309b2077c1098163051e051455f80bf159203140618acb0c46136414785550ab624cc565821303022afc32d890b120e2b141e8867f0bf62b0c3f5822f023616b40b0812f01ee1fba08dcabf011a0a9456086bd157e2b241f781a9141607ac02380d90226047408c811a82c703140618acb0426188c26c80bf05622b0c2d681ab02c6011435040f78d1e03da117cac3011a149410981a500861a841188753055d046e08d852c83d71fac06582a5158207ac40d41638fd616b40b141618bfe05820f5c0bd07da14343968a77151205ca0efcac3157e0c140628623017e030c2ff8ac91596136411087eb0c8e184456241618b5a1fac0b0859a8357188c56180bf053e04bc1b485ff066a02d4066868f106e112a0b1c5ff0b360586347812e82971fac0f5412f8fd61812035cac504b60d94267806a8257282c135406b90da0c943d040499586012405f8abe80930df4563814b0c461f8c2ff893301f208e415f8623051a0a54035804902960df456385ff0fc624cc07c8239103a2104117837b059a027c53b8a89062604ac563881702c6059c0b083a1170a241c1a689eb13ca1ef40b984430db22b02095c17b025604bc32584190846246440783c51112077c41d82cb120e06ac435867f0f7a0c5c34a854303a61f321e2c6bb15890e864c986b486fb0df405f8abe86fb0a3414a80491072052c311837b8fc617fc22043358bfe24cc1294289926615da117c7610ec619fc3118933120d051e56187e30bfe051a0a5cabf158601240358295051a188c05f89331082207456182d515861f8c49985b1066a1a3c32085710e1202bc3b18839013e29dc5448289029618541048ac7062605cc04787a7116a280411743198bd62362144c65f0e990a061448ac8809b2b1410f84cd009a169a045c21f060e06b2019cac7006e022c01980b880930a343118abf018a030c024830309b22b2435a87a880db2b1c04685250c710126499840d15961c2414083d109ae0f3418982fd06f601240ba806d0c710b9e50e8a0113f50aae4c98b57131d08163fe8aca80d701ac1028acb07fe10041828abe8513289c155420580d6188c4998281040a0fdc2008319159108160358205060a2afa102c3ff07ea1152035c62300d621b44998906826b125c2c6406b80d60a343118933120e21a44358205026a2b1c0c081770bb2023c39b8481158104d6146829500d62b1c09a8acb0a42) (ReplayFast.packedGroup 6 0x98470040679586034c07e83c314de3b2c73d804f03fe019c14f82b718b6121415c83690bbe17fc1ce89331dc22b240cf8e511ab62b0466686811416069c00683790b0a14640a287ab00f20e14090862301861f5c485864309b237ac48d891903ae16d471d82bd093a0e8c07c85ad1512027c0e38415095a147410c871b1e020b1c1b58f09064a160c24d8493044a0f7c1118435030e03640b583e9034a1dbc3ba820881f317fc499869901f21432090c04f08ed03e645481e081a72b240ff80d30b5a2a0415740d3809e356c0ff8067053e0adc62d8485199a069c2c281450f56146456483c3189639ec1b485ff073a24cc0cf84cd1ca21ce44698699034a09a41fd845b08ba15041ad8631052a034c31187d7064e242c07c8deb11120b7c16481351be638043d782bd1e1212740e640d3809e07fc23b407992aa164a033c3c303fe067c56484cd030a062403c8ac903fe019c2d68a81055d01e603c85ad01a6030c18284d90612072c22440d3809e11da03ccac1141629bc2ef89330d3201e4311890b11521c7c4834079809e11da033cac903fe0f0c0c2818d0bfe24cc0cf84cd11a61a6413481fd0816113431180c3060a242c12b80670d92246c03c8523055e1dbc3ba853b089e06941fd842108520674069834500d208c203cc3f315821a04505852307be0abc09083e90a7608e403c8341032a0dd41b9821f094e10ac56a82730e391136027847683fb2b240278185033e0b94319830503f910560d88585028a1eac3fb870d0a223802205c9330fa90f0e561804f03fe2b1c1e18399072e173c56484151072102c352441583fe013c56383c307320e5c2e7829f0bfe067c56482b706d224cc00682990c46185c3a98163120d0f0e0ff8ac7159203f4292831e87170d5c163434d82460f2207ac2b706d22b0456185ff126603d2186c4ed069a1bf2165cecb0ac50b265618755059103d6226861701ea1b0c09142c7888613ca0cfcac3158207fc0cf8ac5009e05942ef88630d76187c23b855f0b3d091e56b838b14ee1a620ebc839115e1a620e6cee1159239441b2851d0432083c7228e590399067e5618ac5082a067c56041178dd6045c186419f958a0594263804f0abe2b14431859516422b242ff8ac7079e24ec0cf82470bba04bc18b86c3070a151c00082c705f60e440468525081a090416584f9075e159c0ba803d07861e5a0cfc863079e0634097861f0b66067c04681d6898f2b1426381ff009e11da263c62310c6076a226c4c70899177649d861f0b660c9a2cfc4c9070a04ba2cac61b0c15077609181dc8ae31b0433344b788560d121f3c9190f960f9a126cac114161a044978863121e1e8437089191456221c3a4838b0f9209341f544af906624bc42241cd839a174c76587b1050612da190c3bd06410f0635e8160839b39447708e59093e086438d84b108de12ba0e4c1c9039a11221dec3bd07822b52044cac705f20f3c04444b7895a12da237cee115923c047818ef51dee15a4774846f0d2514be2b6852e8aa3003456382210ddd15260c2800d158e0cfc11086e90b9d105641984148a630fc40cd452f9c8a1302257c463095d13ce1f881e28983120c72c83a3093e1302275cac7079e1afa271ce59016a1e1a26ec1a71999129638684ad0fee1292260c4ad0432165225bc4631e0212be0f1836b07e11296231851d033614c41f843959bfe2b1424a83950b69128e25b8efe86230c44257449f9cbe39d2241ce5d094511fe72e8e7488d315c4241400b8016120a108c2110905087679a821c85833cd416042ad9e6a0ab2231cf370439110e79b82c087e33cdc15641f3811e07ca155c33b0555014e0298aca806700ac018803281fb1d5407e439188fe2b1a077c0a7015203ba09ac3f1026905ae0b58ac8806b02dc297400d801a00d21b2c54908850d6e1af855085ab020418742d38d9a0c3a143cac9099a13aa13bca270d9e27ea102cac909ba133427181490351075615e849e81a3205c4e88988818f11a423185408113087c2d4808901a1013e02786cf1582282c13b87050dfe27ec3d0895512ae21ac3e38364809f08141438ac906b6062c169855f00ae2b0426086cf141609dc027814f056e0752027c4030d9e2b04505827700122b1c19f8ac30e9e013c0ba82210106085406388390c021f8437d839085a72b145618ac10d021f0c3628a0b04ee048425288630c4a24bc35d82d30e1613240c7862705aa20fc50d8a2b0e522b5c53b8514894b2b1c56086c5079e0124252808d03ad0d6e56189330afe1772155c2ab13210a1e56087c30d02282c36283eb12960a1c51386ff06b6167c3e3875909e515fe310881c821f0c3408785ee88d315042348672838f00e432581c70afd061e3ca818702e917ae2f5837e8e233bd477b856908de10fa170c95505c1110e6ff8ac50a1e110a2b7c41b0add1c2e43187b88e07351c1ff8d448c8f008c0108336816b02cc05a86468a73006400d833688871fdc1ca84b4840b2b2c3ad820485932b0c5408538814b02941644203958e080c11084428aff3bd477b80390b76273c2bf46f9867e18ca169c7c5140e0b4a2eecac10f861a0450585dc8deb0b642e9411382262102312c6250c151bce1c08e448527252c14945dd95821c0c2ee461d9c7a1fda2ecc79f0bb10aae15583130c3913ae40a84ea81fb)))) (q (q (q (ReplayFast.packedGroup 6 0x2d629c80b509d907de29e823883bb174c3e081dc83cf045476541e1929609da0eec4b30fe9075e21d849e839b0ffc2b041cb999a19ec0f341c9958605dc32f8695041106b65628309064606b2045cac5011605e20e1ca810d3106160c28ac2807f00fc56241bb8d1a19c20d2cd1b199a0d7c69181f7034906d634d87eb0a0d069668d84050cf5067e2af829a833b079c167418d892e0c9417a8371069106260188178830f17d415241858ece0e1a073c0e70d6d05ae670816a829b174c0a68ed307163ba418684a30a721b920b7c60503f105ae5608ccd076e183a0b3c62f1c89058e51786bd0801056650586a682a3134452b414f872e0e642e640f59e0203d20a6cf0105d211ba0a2ca2f12a6218c09aca0b0299049e50586bd13f504960938ac482430c4425882e91dc10456141839281f3083431c40f586221d1a074c95308f5000e0018ac315962a041a940c782461db2062c1230d39030e156819a815b146c0ce4095886212da044c9330d5d020e499828a80fb2a2c257406794161cc202bc0dd0cc21792027c0bf04b10136666835e807b3c241b5402d8cfe0e140ee40038f9e000c4998ac10d02282c0168a6f00f201bc56185df0a8500b6561804f01fa2b1c07b893300ce013c2af806f000603f42ff8e3d158e33340d88ac114163b2c73d8f090aaa156c590819f159213347708d5b00fa13f402b8deb001a0de41e7833f08d602242d68a77151200f4061886310d238043b58495057a00b4056817f0c36176c0f987d309b218cc0a783ef06be01cc224805d0b0a031c1348145059a1eac0b7870d0fee1af46258ac10d02333472880df0466316c1ad86310ada39142608ef70072059c121865c805b218c43683cf1582282c3408163062e06d4041839901be0aac01684650b32025402640c39266019c2af806f1582282c483861b0cc500f604485ad033e2b245638057067e013c0068deb00fa019c0018ecb099a356c01e87bb02fe13640618632807b3bd423583791266157c03780fd0bfe38f466681b11582282c73d8f091dc23944483861b062e0d7c4fe85330b0a05143d585b5057a03142d68ac7079e2c8456488cd088a0bec046852504820e442b383af007a13e4110866f0825031673388d9093a221c1d18e010949030e0a783fc8113013c03e893300ce157c0378ac114161a04590808910d21dac07a82a0811324cc0378a0b120e186c331405780ce157c4998ac114161af402b407d9266019c027855f00de000c07e85ff1c7a2b1c66681b11582282c3408ecb1cf63c245908ee11592067c7288d5b031a0614588818900ae08846f58c4b044e0de41e786f908d60d7c023804102fe06d40418585062a0c5c2c78389028a0aac1a586eb01d21eac0b381511c02316c2da87ff0e1a0af41ad87f70c6214ba037c61f0989015e42c83c913ea186c30f831680072b0c02780670abe0224625820d199a0d7c2c28ac10bbe15c449987d51bd611ac0cf8379001a0e74564828307e639446ad81450f5616d40018623017e030c483890b1086316c436886902c619fc48d880b070a38ec0c0849d024a121c31882ef05ca0d6c2e184f100f9000e02780670abe24cc04487d51bd611ac6ad8c4b041a33341af8585028a1eac2da80031582177c2b8839d15920a0c1f98b21033e133472880c50b5a13bc40a854100de24cc2ff8ac907e6133407c8057029e0c62037ce3b057a127412c8c5b06b618c409286c70d862d8c1c2867f14de1a0418b880f00de140a062c04f00ce157c49980890faa37ac2358d5b18960834666835f0b0a05143d585b500062b042ef8571073a17fc56482830aaa156c590819f099a3944469869900ae38ec15e849d04b21a0c62d80c508be116c063835b0c6204943618b63070a181c0ae8159115615d203ec01f050d01be4ca845f0bcd015e07c88af030219fc23c4003809e067c564808900ce157c49987d5030a03e471d828f031a312c1068ccd06be16142ef85711bd611ac1ce828307e615542ad84cd1ca2356c0a287ab0b6a0af424e80030b5a13bc40a8541024a18c41ad8c5b00ae08143668287043e01040de806e800702240cf8ac900ce157c4998185051e2c440c685df0bfe0fcc2aa855b099a234c09a85ff1266234c13483350aca2b042ef8ac9024221a4435867f0ed60c5c336852d034a05ec1fd8003022a01f41854135824209a42e7825710c621a4435867f05ca1dac27881c90d2a104c22481ad089e116408a81bb0afa16a2092cdeb073a39ec7848ee11ca212d428e8219041e12b4231824d033615b40e183f082432b0449985df120e187c09740f9801a14841e782f90df2088404184730776239c34c40c58bfe12442cd8269034a0fea044c0f90112030c0628623158e17fc56483f300ce2c84499819f099a241c434886b02c604d43b581f3029e0fbc27584f10add022607c8ac715920fcc02780670aaa156c5908933033e133427e81210b5a20540448121033e16b403385550ab621642c48ac715920fcc2668135029e0ff408a84bd097601041434089879e0be409a8089029e0fbc22483fd0a2e107c1348459022a04941a282cd06ba0efc2e54135958e0cfc2a84121809e067c03380f909fa1a642488269158e2b241f985550ab6133419f83cf0aa2053c22483fb09e204941df83b881f32b242a4819e81a7) (ReplayFast.packedGroup 6 0x1fbc350852510c60e5c27884f9081a0e240c18ac104420194179864900860ebc564807309720ef204dc3b50ace00dc2e34063958602c4146402f80c600bc04d80a505850a4e11a829283a3289c42381d1046a0b42163cac30bfe0c741c142b78bfe2b0a157c3690fca092a142c1cd158505f6272857902f61a440be428395861a3c1ff845082df0d840b7426f8b5a2a2c54082af159106d605981b4826b2534513867f0269099631186210539004e0c8800f0026157c1b140fd8bfe03f431f42559bd60de42358494849b152c2f48174845f069c67083b706b5060e20685670a961a7c0bc41118d46036a087c1830222043a0d1cc5b1a360c8438381a3044b1c0c2a941fb83f61cda0b7cd1b0cf605ba111cd1b090a0304301855919c22b0466683b70ff60ada082c087020a037a030c3690fc20a7202ec05d00c1015602a81a883ef1c6c0fb4215901a17820fbc2c70ac607da104c2c703ef0ba40fb4045808a08820fbc3f10335001e154800683cb18841bd413d827a09ba0b3c5d30f16059a07ec64f0481000e00180fd1585071e36482ef083906ae3fb834c8187176414d82f1018503164b5896d13da03120c3c0bf0f3505c60e381870b7503be5608a110e5a0fb2001cac10006188424087570eb219fc499890680a301440e040d392ae04aa056c3d5094e1554056400380062b0a057c3c90123186c3314003958224cc2ff87eb0006074c069806701ee282c34086bd0d96079407781ab015e1d4c30d878f0fa610643e881f302e202420f2c0d30006019c07b8a0b0d021af41e7808d071a09841f483c504ca1dec2c881aa83c71af436d862882e724bc28a4091879e024413083e907da1f2c3b986f7045e0a120b4c5f70895034e0698ac281cf218c2ca863a81a7034c560402d9cf612541b2828f0a3a00b2069c0030d7a2b1c2ef89330f7601bc0974079820e01e2068ce7b052a0b141d184ad0556066c1f882bd0e36086428e84b506ca034c6f5402d87460c42001cac3159600b4560848908062b240018a27081e1044182855f0d7a079410a8298805b00b43e780f7029d01e602083770e7900b65608ac300060edc0b98379158e0e7471d82551bd611ac565855f1ab639ec67081691c0212540e981f71d961b2c0738ee1199a06c413583a106460a0c3d5870d0fee07541d18e510a3a086438d84b11a5e3b2c7708e7b1c0237ac135832305061eac38687f7073a147410c871b14de1a045058079049a0e7c3be87070ad61e1c72c85d30ac60b2c0f183f105d23bd42b485df038e0344016842681cf2b1c5378681141601e400180e683ef2b1c126800303a61af4565855f03fe148c04f868114160cd434c820903ee0fac3e4861883ef1fac31481f682d3000c0b98acb0abe200435e816302d207fc565416984960da40ec892f158e145411c8a89059a05a4444841682e72b040b98ac2824b2b145178863024a187c30d8317056505ce5628ac71596157c0018801006a1af40e98a2f02c607fc3408a6f14160a6423e848d04960da4314816902f608e439685e307da011c1114169958e29bc3408035125e1454213817b047229dc04f85e3044a05a41eb8913123205cc130844683cb07940e0425590b22b2c1b58ac70f9e2b2407b8403029d08fe5628a1304aa08fc1ae436b922e11e21aec5a3100d0b8e71d84b50ad638ec563851d08fe138c171435b8ff60c821abc6230ae50d3614d878703ae030a1a4c34915810816499834c819b3b2c1d181d7040a396408a80cd01661bd20a7cacb0abe194c0ff814e86a715042308672863f2b2c29281ff063d0d3e5618419030a048a1a5ca8106690d262d1867c829f053c14c43418c461c3a19fcc5b199a1fec3c5867a85b321fc439890e829b0b640a641fd959629fc4a68a0b0d0e1a340fe4315862a17aa193c67b0641039e2ef80e70a85002e2c6800a864701342c3432186c20c6630285a0862b191c29c874281cf289c073416782ce3962178c51d03ae0e7417841158432083c08a4311895a086418840c38746086406143118e360aac15e83f10335049e513894b024d0b3e2ec82a105be0e8c71e84ad073a0b3a186c2070de5087620d842f0751030e38d8311043a0af406141d1869e2d1c0e842fb809203da17ac5a906dd0b7e2ec87870536075c16f42f19c7a1e1a174cefd05910a6e728829a856f0d840b741778cbe05da01ec2b70fee147410c820f0f121e1c72c85d30f6212c4155803d03c50b7e1d1821905bd0b9638d82bc822b1ec425882ab033600f61f882bd022a00f2167c51d05560864167819a85bf1c6c18882c7057a14c2167c71b057a0fc2102ce59093e086438d81210556078c1f882bd007a17bc1028562810702dc075808285833c0c16042cb9e06110a01ecf0300790b267818356858f3c0422142bd9e0200f215cced51dd10ade6fa85c485573c24231421d9e120872150c80b09050a6e24c8482851f0af4241428b90161272141c78d0c1109de1c08e4684c320c455f42238b92088a0c6c18d05e1096636786d2849b28341f340c98f560df41ca408583221734064808483a728b43f6417783a605da121c3bd075d08c61798320844f10ac1a4414b8b62052a111c6ab08450826394872d075908161e385d2822b045416541d38d2a074a0fccacb03f20f820fecacb12a60f820fccb8707a5)) (q (ReplayFast.packedGroup 6 0x740a74117822e2afa054c21d06b1006600d801880c702a403141b5843a06ea05bc0b7036904160828abe85ab007425041fb84a207ea169c01d063d0b2e128822a8587094433442bd84a21672158c711157d0ab612886a0841b094468d820d01810aae03f811482df346c0b7424186fa0fda11fc1cd047d078e19087bf00e1066e25687f703c614740cd821905ca0902141c71b04db12b40f182bd04b309040cd425180062afa120c2ad003a0fc20fbc01d03ed05ee0bd8aca837706ec565421d95022b2a104c01d041103160628aca819b0074066402d803a00b2068c01d01a1045600e811483db0074165403d803a00f20f2c01d0439078e00e82aa83b3007417d41c383862b2a0c2c185159505160a28aca80a7007402940f7803a03da0e3c01d0561062e00e833c83070bf45654167803a14220a8c01d08a505361368aca828f0074238413d8ece2b2a074c769159503664a98aca813725b4565407f8f0e01c2039c17500fe0b52017c1b10426149c73d8e51073a09ac0b3401d92a600745638a61005e01cc561402f805e254c5608a0b065901ce540868d14ad01c6728839d0f05007600e802f158201c40e38ac280e31af40744021811a14943f480bf0d1500761218abf0a4a0074046802100e201dc1da81ff0fd202fc01b830e80e30f3c55f4021957e0f3c55f82430a4a00740ff808d0fd2008403b83b5006e05e4020824303fe149455f808d003a0ed401b87e908820e4403b817901360364182866503021b0449987d10c8100861218623027900761218abf011a149428285d7005e2afc00e8933079e1b0427b85050a021b2427f89530042188c483886902a1008655f82430d4202342928407081a060c2df82210dce207c0218072803b00bc55f850509fe023405f83cf05a6008400e895300e209642df86e7065a207c564886d007d04f6563808d03b104d601f80198032007418d407b90d219fc3e988ad0fb5018635e8ac0805f0184499802f031607fc5618a810abe0b0c1468089120e1a3409e407783c60ed2030c02f10262afa019c621028d00be5608ac30fd601845638243157e1a8406581ff0a4a02342eb866915862a042af8033016600bc3b282830c8a079450583cf00d900be1218abf00c22b1c04685250cd21a84065803300c22b1c1218abf03fe14940468135159219a42af82990496064c0c8822108aa14ec017406d81960234130824104660014356403395862a0405f8623011224cc2ff834b04ce028c0e6872703d900be56382210a4a02342eb83cf00da0ecc01983b102ea01dc03d830f005d04d656183d9053e2afc561869b07b2157c05f86d704a204d2030cabf03fe2b0c1ec814d15920a7c34d80bf00c2094409a429f95861fac49985ff0492048c0a5863c84c7175c04d413b8276235a121c003157d0536530814d0485093e436826911060db2121c9530bf22b0a0e3c68d0f0105464998ac3069e2a0413687eb0b5604f20a6c69d029a0514560414d818a2afc0ff855f00fa188c0018ac5064a1e4423c83d1029a148c0e3869f0b9a063409c87d8829b090c0a8847907a229144998565157e07fc2af807d04ca2b0431182af0c3e282c56181c304da22a413180010b561734040824f01e20532121ca811585054630f861b02a1058e563818302c60bcc2498242853b0a7414f8191060901b6364806c828f2b0c0a3837a85d32b1c470835085b7188c20642d195820edc66681b107423384135832082a329840a841af835e2b2a166c42d08620bbc2a587b702e904ce1898525098604cc23342b7958e08841fa423f95861a6c3f585f30895063e0ff818f159508de2688354831f08040c781f883c701dc1c841d981360e420c7ca81158504fe3508411027d05ee540826d07a505ce004847682c72afc04683450baa0bb40c1414d856e18fc32a838881932b0c34782db089502ce0d086b9053102962d08707044a0d9a03ec6230c420a62038c16102ca101a01acabf15862b1405281e310262b040388ac700fa00d42bb80c9158a2b040388ac700fa24bc47282cd105602ca064c16302f502ce4318a2f031e255c270407d80e238ec5638ac10006346c05281e3102616340ff80bf0abe37fc5628e7b1ab60a641258ccd032606841b482bb05522b0c69781b1060607641d085590192149c3d5807d158a0514560407d84e201f4562855f017e07fc4098ac304960da414c81a103b22b1c48b8819158a214449780b311ca08e42d7823e81672b1c36a8313013e058c0b9407d9bd61c3411b833d1ca200d41c7839d058a1fdc28e8219041e01f477082d10166153c0b9870704de15ac0b58ecb0f0e0dfc38d8e5902420532168cac502c605ea11bc439158901f603e84da80e302940f1800303fe02fc2af8525011a20d416882990322064c2e6822106060f3c11b82ed09be1bb41dd8071061d0b460018ac10d721a841688ac5125e0ba43da8863120d0ba60658a0b07d10b4604681e3017e0f3c06d413d958617fc09e42c386d21f8c14f428d8c46188423b41e3958a18340f18ac5014a07fc2af816508ed078e0528ac303fe157c0f18abf15862b1440082990342173400087f1145e0cba0f1cac50b6e24dc2bf40e7925e058c517880103c61452058cac5170a132407340a5958a0f0456040658aaa156c5638abf079e000c41a808d03fe) (ReplayFast.packedGroup 6 0x24456140558a1e0192025c39d0125010e25a81d480773944021403380ce2b02017c39d03a900660578523157e0fcc01780ad00322b0a017c1ff0ab614ec0a3401981aa2afc05780a9015a00640198abf017e1b34185820d048601846ad80af06f2033442c8deb08d6218c700849510da000c1ce8e511a3601540238ae9007616fc666835f0ab21eac3868043009602340408e3b0fee147404a802f0132000c1ce8e51015e0de406688591bd6218c70080331ab608341218d1b0ab21eac38687f70a3a11ac24a804300c219ec73d821b0dce3384770826b03c6045204cc17506120db423a897512e225cc0e983e907da03bc21b85a502aa1942017c24300c22afc33d80cd10c6380442c8deb10da02bc1bc85231a3639ec00183f30866144c1778743016a34bc67086e7005e026202ac1ff157e033442c886d015e090c291834300aa135c06b8513085608a202ac0af157e033442c886d06860f3c1e880bf0d9a00640ff824300c2148c1f98389011e0bac185886310d221b43e98957103e00fc12781390512124411685ad00a9035601981ff157e356c06688631c0221646f5886d015e0de41218523012a122c1148e3b01ca0d0c2df80d518de038a072c2430a462afc01981ff019a21b442c80950452023c2458e3b1ab6218c7008deb015e0de41e880d705d631bc071c003073a39441218d1b18b612140608c4b09ba15643d5870d0fee14742358495058a39ec0d2806101c902b6056852300d20af424782c281530aec2ad853b03d102667708114809707fc291829104520934113401980c22afc05f80cd10c621a442c886d000602bc0208377003201e4083804b01320d0c49f83d112160f8c07180a9011e0bfc3e986350c6e1a5447088e507990396373856b1dc20aaa054c4cd035a02d2019c6210092033401980e5019a21a44358abf0006012401980a90045039636680cd10d221ac4318abf0486000c024803301522b0c32f885910da02bc2918179007e144c26786b508561e942fe81f303fe08a2011c2430272008c561865f0a4607fc15e822904f2023c30a81c9158500ce42c886d015e000c55f81e701ca000c384891312322afc367886b10d202bc1f98ac30cbe21043f1809100661ef40ab830b0b5a29dc5448a8b04fa091c1438ac1143a0caa072c0411051034608381191081001e00385a8819b2b04505832d12aa255c4998123120d02d610d863280ff38ec03f401d8e1a000c1ce8e511cf62afc2b580d11c76030c19b801c815f2b141e08ac0815302a432d81868153076c3d683770082079c1a140a7817e041c02080dc813302341e780e481231b34089866080d722ec1e940658ad60072021c28b05420e7430e40319c7a39441474029999a0d7c1358326804b21a405381b48007000c56080d914160cb443486bd0ba2102456140038062000c0218ac70486149455f808d0a162b145608a0b03c22b2436281ff004a175c06f823301e603b4014830700d500c60018ac300862b1c1218525157e023456086c5141607fc01285d701be159c130803102f202f4002864f1081010e56380031582282c0f081d8804b0f3c55f4003804a0244563800303fe03dc5638525157e02341e781ec804b2b1c2928abf011a0ab45608397073200d40128ecb03f610ac0dd86bd0086046c17089570409010e12b84ca804b2b1c1cc803501222b2466681b10006346c0608525157e023406181ff0cf6356c5608a0b079e0de40128ce107421af41e080f70ab2380412087ab00ca010c6f580a904d60c82032cd5b199a06c456380031a3603045608025074215643d583c1048238041cc803506f2282c62d8933045e01bc0548deb10b202ba021c25d099e159c34f8331007d00965638399006a0de401284f109f20e5c0488ac90aaa156c66681b10006346c0608abf03fe1fbc15680c31ab613342e78633009e06040218c5b089206a40d3826901320d4c2ac837d0f56019462d8c4b0349019605a802502ca019205ac2951c0202a46f5820512aa0852054ce5101223b845638e7b157e030c71e870d0fee0a3c2b581ab0f0e0bc42b48e59056a0452048c1271581009666681b1158e000c68d80c10cf6356c5608025024e0a0a012c2130ab21eac01281271dc100965638ac101222afc04681ff055a07ec0f2842b04420e5c35281a1004a132c08d82e112ae0812048c0031a3633340d880c10422356c08f809107820fda048cac70cf62b0466681b104ee2b2416983991ca200d41e08e01050602a45608a0b1bd62164499890700de0242054c2130e1a09ac76580031a3639ec33d8d5b1c7a0c84335856b01520a3c06680b50f0d0a0e0ff8ce101ee11da13bc127158102a671e856b015206ac18a8d2e84172b2418483fa83931f840e440a99c7a0c3410381d70536086410540a7814e02a2105c20b0505098e135816e84b30d1c33d878a82831d7c0a041dd925e241a07acdeb0e4a09dc72c847f04321c6c07a81dd0ac5082616b8ac283b72b1443181da83cf246c38440bb8572082405d81e709460b22036c0bf00d907b613183b0802f004400b82b68187094441a400380062afa05dc25903da0b02039c0bb00e50076061801d059d06ae0d5801d05bd068e29483dd1595015e02b8abe809b01340d141778d7205da126c251059908de10e8237159506ee128824c829f))) (q (q (ReplayFast.packedGroup 6 0x6940148c5b033e338200cc0491ab5004600880bf157d004655f8c5b0d66090c68d8ccd034e312c05240079582006455f800700220ab406583cf048607fc3f780c3011a00cc07b86bd14162b2420686cd01be09842b3838d008a0c3c084810b07da156c2aa82f303661cbc05783c100d20c1c04e8231074a0664199803e8033006c00381ff0066004407b820d001e2afc1e780c30486023429286bd14162b2400c8ecb1dc2356c6f5846b1a36316c625869f04c217b405e8559087e1eac1e081a50b6a380400e401b957e00441e78243011a001c01980f70a4a07fc34f85670dd5004600381ff157e38ec05783c10036004400f802f009e06f403c86cd0dd500be0038e3b0782083400780af1c0209541bc867b00663b846ad80031bd6090c68d8e7b19c203e42ac87ab016200bc666826b064215ac3c381d700e2045200fce3b015e0f0401980070486003c7008255041a356c68d85ed0ab21eac058801e8023000c019800f000e02bc1e08e0104aa38ec6ad82431a36083462d8c4b002213742ac87ab016200bc1bc8ee11bd639ec0d2856b0f0e075c0388114805b3bd477b859908da015c087854d022d007e56480191d9639ec001802f07463b84136871b00960862008c933000601bc1e080af0d7a282c0198ac900322afc6388c6f003e1c5427386570caa0464008861b0c5a18ac09783170cfe21b448282e713f6207c33b8a2d0676208c2c582e90ffe1e642bc81950d120c1c04580930e45004671d83c10021006e55f8623017e004600189331216244c48c82431a36316c24280c1001e001c05780331ab617b42ac87ab0022192c01c811d1586074c04481708023380412a8379159200647658ee100cd003e13d801b157e003c0c9800310b2245c23c400f8022003c0ff86a50abe24cc3ea800280372afc04b8ac70036157c08d895512ae031a00dc097158e245c1ce8e3b0486346c66681b101822b04509827b03fe19ec6ad801b10b20d0423b8ce101f20194135837d06c20c64728802d158e245c4aa89570fa500b62cb8ac3052a0b145628e0106f200cc56480191d963b8433d8d5b0486346c73d803d005a3bd477b846d13a20f2c1bf878b1a5d006e561808f1592100c04b8ac704f62b040ff809f014211dc14c824b0166006c47088e50af202dc56088e111ca15e42ff8933122e284c0bf8081015a1c8c2bd869504720b742d18389100e03c408140b78b9a000405687230d2a14aa056c9331582284c2d5823905b202f2050c6230fad027e0ff836904ca1f5a047c097158e245c04f808f084a0bfc5608ac3016e2b044728579010200d419280870472065410f8ac304f607fc040803515821fac14482690142188c3eb40a188ee02cc2bd8131036d027e04b809f158e245c42c8340813f07fc5608a13012e2b1c40c80a115862a2c34d827b0486092c1b48ac103fe02cc23b8097158e245c38b8a13013e2b1c48b8ac1062604cc1748579144e1c8204fc22901960d2404f80eb019e0ba40f8824514d621dc11e40a1848608ac1d380ac813f2b0c545869b1582284c1a4817d050a05a204bc27b158207fc12182ad01861fbc05d8ac3008a00cc0a88097014209ec121808d01760ab4022803315862a2c06581ff0fde284c201894b02ce07ec0e280b7013d0286066824b029e02841fc813f02861512066ca8b055a032c12181ff0fde188c05f8419126617fc2d58253027605f2022c1ff159203dc1698045053102ee2af800310b2245c23c40b59236245c0c640b19bd61b62057c003158a02c401a816110c605fc3688662814b34bc29380a4815b0c4c2de86b0813f08fc0be4099944e2b2204ac7eb0281024635e81d080eb26b44d588d280c71214060855909b900a6666835f158209ac014839f0e0e0edc3be40299a3600a202ccd2f1a360cfc02c406180e20f943d8821700bf12c405d405d95862a2c13f806300ba09243a2405d8d721f943af882c80b3316c1bf82250395015607b814e80371a64308809e800f188410480070486142c5628e0100c22afc048885904aa07fc02a801b00ba1bac71d8033159200647658ee106f2090c032806680ab2afc561804900b200cc56480550a16018402f893f00ea0254053803e812b2b1410f84190b7206dc045830701a2015a048c933120d017e562821f04be04d42dc841880bb14941ed405990da003631086f0800f1884003886d0de1001e104809500662b2400684d903fe188456187e100aa142c5628243157e17fc4998339012206540a4800700662b24104812d0251001e0ba8309041606b402c830105ee017c02e853b0476147c00340918a162b14310806100aa00cc56187e10bfe0ce40018abf03ce2b24045804101a20242006c50b158a003455f40758006246c48540559cf6133c2858ac506f238045618209048601840018abf158233343628a0b0256034c0d887a11006252c3e3867f1bd609545648ee10ec617c400c84cd0bde19ec7658ce107421f8403a81ef03fe18a4625826b02de0154001891b0e11015604c8e3b0a4a054c061806d1ca2316c02a843f037d026656480191d963b8403340958c4202545608ac302fe21a4435831702ed025649989068127073c1fd409180920372033ce7b000639441ce82c510860e8c0cd4065999a06c468d80c115820e842ac83b719c2098a030cabf0092) (ReplayFast.packedGroup 6 0x1b7410080c90452013c065800507da1c0407e401f957e007c1288023158e0234017818f0bad00be56180390626005a011c01b1585007e561801f157e014c56383cf011a02fc18780031586008c3958ac9005e2b02011c0231581015655f8ac7079e000c0c68ac500462b02029cabf158e0f3c05f8104806f2afc56383cf04a214d417c80370b81002e55f80471ab6094468d800b023e19ec14a8c4b009901460078158806702ac2d8803280973944025404f8bae0622025c00701e90126003806a808f001c1044045800e026a012c0070049010e003829f159501060038236807f001c0bd403d800e06ba01dc007036900e6003821c806b001c0624033800e0d3c565402f800e07f2016c00703f100ae00381c28053001c0c24023800e0512010c0070345007e0038674803b001c0c1401b800e12aa00cc0070951005e00384d4802b001c0a64013800e04f2008c00701d1003e00380d8801b001c33c400987c2001e00b800d1266004c55f81ff000e157c004840f0822100c24486a5003d0026003855f001e37ac00b800d157e11ac4998013121624640ff839d1ca2316c00882431a3639ec5618d2f0fd6144404481d300c62b14700817106f215ac24a8009000e003c009800d158614445628325126617fc15287eb0112005c55f855f121607fc1218523092e09bc28982670d320cd40ca868f11ce02d429f844b010e00ac0e680b880133b2c00e8a8b10723b8471d8015058a0e8c25681f70432006c3d5801900110076006893300262b0c2ff82a503a61fac04480171216246448982670d320cd4051868f019222ac454844b140204dc4c44013800e07fc2af807d03422b0430f861b062e282c00982b31c01004e0088017073a003c6f58007001a18842af862303fe090c62d84770446346c24280c108d2356c0fa85b50026149471d80431cf6006c10c820f0a463b2c1578ac100fa0684189801d1dc21c6c0908ac91266282c092837919c2333433d8c4b1ca215ac00a805f03ee085c158819d07c900763af82928027090c68d800d18b612140608469001e37ac3108d5b03ea001c2af8623157e07fc23b82230b6a3384560807d055e312c00b839d1ca224cc0088e7b002638ec00d80430432083c24481470b5a02447708ac300b2039c186872500c1004e003855f03fe004c03e4017800e090c5638525002e188c31082db157e080c2af808d079e053c0a884f503d9005e5638abf002e008400e800d004224cc56182490d362a2c163401d803a023429280070abe0b0c14e8ac306d200342ff80890d362a2c2258335039900860ff8023001a2afc5638243000e2b2420180550fca008404682710a4a24cc56185ff0a2210642dc80290b5a14dc29d823b11a61a3c134844b052e09d42d4402995922b1c00384030abe071a011cac7000e2b24201805507562b12010c93310da241a00fcac30c9a052c00f400d957e001c409800c80372b1c71d84b50095005603f8ac6801b003455f40138abe06440c9848905a900360038271001a07fc2af80bf15822b0c342824b055e02cc15482bb01f6040407f80130036005401a8021000e0ca425f818b06120bd2010cac9010602640a0401b801a001c2af8685017e092c07885cd01020e22009c007158e005c042400d809200340098ac3158e005c046801b079e1494003855f01860544010841109ea01dc0394021800e157c0a885ad011a14941618ac5064a09c416a8491032209a415182bb020203fc034825a80372b14028800680272b0c0098049001a18842db8ac7079e023400b87e51266001c2ff8439021a100c2af80e100a5004e0068ac7009206042db83cf011a18843f2893303ba1c642fd81de801b00343068ac4801b001c2af82431a3633842c6801b0bda15640038ac1076e00847708271199a07fc05f80a9031600a41e88187005a0414135816f0c1a003c1bc8deb08d616d400885a7007639440548007097e0c942018621126639ec700872b007e15ac00981951c760b8c3c38219041e01bc03884ad001a07dc43480231d9500a631089331215008601085ff15850086560801b12661d7c03a82bf11c2184a00fcac9158613ec13f8a8b0cbe13a4417843d108a139200ec20109f5006e5608ac91586020c02e4013800e014405f855f03fe0c94121808d079e030c3f7816700420c3c1398197002500261218d1b199a06c40608ac1000e157c0ff87eb18b6022411181a708ee00242ac8527158e204404683cf0f0a010406d4011800e00441218d1b0c42356c0ff855f051a0b42008c00700222afc33d81ff0abe007400f8011157e33340d880071582090c68d881319c20e845618d2f0a4e00a40b68933000e090c68d826b1216312c366825907a2006c34b80a70c1a1cac0bc402980222afc560801d1586001c409855f03fe02cc157893315922a2c04182350736091404a89a70501007e56180071582144456281731266312c2ff82a504860abc0448ccd18b6069c68d8ce1037e1fec637836102321e1412c8d2e803b004455f8ac7000e0074409855f03fe2b040598d2f1416007c06182ad079e153c036401f958233340d883a10486346c293816b068d007615680cb048607fc3f783cf011a001c2af8ac101660abc56185ff083202242dc80db0382011c02081510dc616b4505844b0dee0fb200dc2431ab6)) (q (ReplayFast.packedGroup 4 0x4002800300120114015869d000e01ec565400980022b0c012869c800b000434e8ac313da0092000cabf0c46002430f861b1586010400e800107120944189800d16a20444013800b009d000655f80050012003c13282a70c3e2b0c023862308ee00e401680150002186c020831304a200742eb82cb001a2b1c2ab855d002621b442a8719158a0f3c03481628013187c30d8ac30072080401e4005800a2afc69782511a36007c62d86030a4e33840238d5b0cf6312c0264005800a38ec0048e3c801f2b0c00d800280172afc56383cf15860bcc0dc802a800b2b0c01c802d0026007c021800b000a2b02005c2511dc2011c6ad8d1b003e316c24280c10c0619643d58deb096a2afc73d8ce11a5e094468d801f18b6180c29380471ab6121406086590f56002c561801b0062003c76583a31bd600e400b801d062600b4008803b0b12063c49986a918961a7c2b38ac100b21bac02882070095003e55f8ac30072006c563818f001e008412881eb00b600dc02a4009803e2b0c01c85ff005224cc019800911ba008c561815b02ba11e445d80188047005409180491215002656188b3115e00640af803e800b2afc50786bd003e216423c891d122a1b7c563802f0b1209440468003158600e422b87eb06ae17fc499803509a60e242b380090b02) (ReplayFast.packedGroup 0 0x1586)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008840000000080009000000000000000044020001860100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008840000000080009000000000000000044020001860100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008840000000080009000000000000000044020001860100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 54, 59, 60, 77, 86, 90, 156, 159, 175, 210, 215, 219, 229, 235, 250] 0x400082008840000000080009000000000000000044020001860100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
