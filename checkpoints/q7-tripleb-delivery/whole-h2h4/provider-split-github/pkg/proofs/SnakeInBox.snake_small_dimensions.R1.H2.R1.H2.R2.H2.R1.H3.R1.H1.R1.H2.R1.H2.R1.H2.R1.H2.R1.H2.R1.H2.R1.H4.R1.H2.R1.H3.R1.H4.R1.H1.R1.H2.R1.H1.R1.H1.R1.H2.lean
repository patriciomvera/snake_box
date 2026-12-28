import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x10f1b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10415f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba16c2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5602c)) (.fork (leaf 0x1622bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb8d6a236)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x120810)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10e1ed)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20230440841)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11f80e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c63897)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x79072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f899) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x121892)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x109147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1101a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da39471865)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1131a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc59897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220430841) (leaf 0x12c828))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x6604c)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbbd702de)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x112a23)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1822844f89d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xcad8e240)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1161ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb6d66234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102175) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239452865)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc758723e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x640a813024043084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbfd782ee)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xced96242)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1151c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3583b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1161fb)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1101e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5a034)) (.fork (leaf 0x1622bc4782f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb9d6c236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1722dc5a8b3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11718d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc9d8c240)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1121ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023e478881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e81d) (leaf 0x139842))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb5d64234)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xc658523e)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11d88a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1762d459833) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xcdd94242)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b44682d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xc4581300)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437831) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6b056)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43b839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14227c4e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xcbd9031e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x124818))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc7d8830e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4d897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3983b) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x122814)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1141b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744d895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x102169) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0x10116f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043e841) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x5702e)) (.fork (leaf 0x1de2c45788f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb956b236)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ca31452865)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1f63ac5d8ab)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x11518d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x120890)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x10f1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba15426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a855)) (.fork (leaf 0x104a07) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb5563234)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d4568a5)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xda1341680d)) (.fork (leaf 0x1822c457831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17e27c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f88e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8d1)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11d80a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1f63ac6d8cb)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d459893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1822844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xcd593242)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae324638c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2b45288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xb355f2bc)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ee35c5b897)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437851) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1161a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xcb58f240)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2344580d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc758730c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102151) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c54869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc05792f0)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744c821) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcf597242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1181c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15629c51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722d4598a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1da2c45688d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x138840))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d1a7) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0x10c15f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1111a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5b036)) (.fork (leaf 0x17e2bc558a7) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xba56d236)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xca58d240)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1131ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1722d452895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f42e83d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2544681d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb6565234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbf57723a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2cc51833) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e899) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xce595242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2cc52895) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x17a2ec4e89b)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc4d82302)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1021c428831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1d239434865)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43a869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1be36c678cb)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x121812)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x124898))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x87)) (.fork (leaf 0x1622bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xb8569236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da39462865)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b454831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc8589310)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x10115f) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x122894)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeba20cc63b0d65105612486130cda182a205caad103222f2201c1e51616077a200c8c516da230a1e3c485034204bc0ed43c3907e21621e0c2bf15610efe1b283bd88c610e21ddc46514ce2a9a1d7c8cd075d0ee618d8301076f0b241658226876b0b0445283af91a208ea1d6c25f044d01ce039871c87532a9c231808303590e9e1ad8a5307390e8e52b8440873b1fec4d38968873321e443d822886730ce455688cd118d0b0655588a1041a229215ec2c1057a089a1cbc26106510e5616382c5044d0e4e15282ab04690e4679c8f4885f70bec6d0438f85f6367a1c3c2fb1b390e1617d8d9a87070bec6cc427584ea32d21c0c27519650dfe13a8cb086fb09d4657437584ea32b214cc299194d0dc614c8ca486df0a646514353853232821a8c299193d0a6e14d8c88869f0a6c643434d853632121a5c29b19050d2614d8c80868f002c63c43458572309a1a1c2b918490d0615c8c22867f0ae4610433d852e301214ec29d17e90cee14e8bf2853f0a7c5f342bb853e2f92142cbd705760a145e4433785762f12042ca9d01090cae40d899486530c4c18043218c6a1aea188c6c10c2e1a5a17ec5f30bea2af217dcd950002365a17ac63f0e910bce038806a80532aa413c802905010b9e550869716721a52172cbfd17fe0b8e2998aa48547151c556429b98fa092463f429999363274320429599162bc46464283996e32e408fc11f154219a213acca9049a32aa138cc6b18d22bac62040c181823152005c00b18ca3154139800b055e0ae46328271182e309c61c800b05720a5c632827118ce31346278c41186a30941718c1484e730ac5738c2c84e331546068adb181d002e1728275057230a41578c1b0546302c14e8bfb053609cc1418295053209c40058f471e8a2e2a005c00b173109c61388ba685330a645d84295852a2efa141c283179d09ce1398bde85370a6c5f6427585720abc14b829d053e30f461f8c2d184e305c60c8c0f180e2fd45f382e7050a09d45e38bc917862edc07c8bb485cf2f5c2dd8bd285cb0ae4157829718a2314c62082e11872309c60c82e3980a2ff456c8bfe85c331046158ae118590aee15d8bb3047a2ed215dc275176d0ae660e824b183d0abe14b82a318110a5e15782b9052e0a1413a8bd917b62f4c5e38bc917862edc0778bb485730a7c5f442af853a2fda151c2a3053e0a6c5f542a3853a2fe214fcbe100062f8a14ecbef048e2fc214dc273052e2f72139c28304e62f32141c29505062ef214ac299052a2eba14cc29905363d147a18b888537002c5cb429984e22e9214bc273050a2f2a139c28304e62eea141c29505062eb214ac295052e3d0c7a08b86852f002c5ca429584e22e8a142c27304ea2ee2139c28304e62eaa141c283050a3d0479f8b84850b002c5c9428384e22e8213ac273175209d41418f3d1e762e02141c00b171d09d61388b9c84e709cc13a8f3f1e7a2e0a13ac00b172109ce5cf8271953a2e6a005ca99171900260048b37001509a60048b350015094e0048b33001509460048b310015093e0048b270015001e0048b11001500160028acd000d09360028acb000d092e0028ac9000d000e0028ac7000d00060008ac5000509260008ac30005091e0008ac1000508f60008abf000508ee54f8a9b157108d654e8a99156d08a654d8a9f1569089e54c8a9d15650896548800a84432a2c005421f9512002a10eca450015086e520800a843328fc0054217947a002a10ac831000d084e4178006842320b4003420f9056001a106c829000d074e413800683a3209400341cd9046001a0e3c821000d071640f8006837b1f8400141b98fb2002a0dbc7d7001506be32e80068357196c00341a98cb2001a0d3c657000d069632a80068313194c00341878ca2001a0c1c64f000d0606326800682f7192c00341738c12000a0b8c603000505be2ac800682db155c003416b8aa6001a0b4c551000d059e2a7800682cb153400341638a96001a0afc549000d057628d800282a7146400141478a2e000a09fc515000504f628780068277143400341358a16001a08ac509000d042e28380068213141400341078a06001a082c501000d040e27f8006820313f400340ff899e000a07ec4cb000503ee264800281f3131400140ef8986000a072c0070982001206fc007097e001206ac007097a0012069c00709760012068c00709720012067c007096e0012066c003096a0002065c00309620002064c003095e0002063c003095a0002062c00309560002061c49f001102f624e80088177126c00440b9892e0022047c495001102362388008811711ac004408988d2002203fc42f001101f6216800880f710ac0044079869e002203bc34d001101d6126800480df092c002406984420002033c21d0001019610d800080c7085400440618426002202fc21100110176084800480b70404002405981fe001202bc0d500010156068800080970334000404981960002023c08f00090116045800480870224002404180ce0002017c065000100ae031800080530174002402780b60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29ba24cc005106509a613484988d47092c2ae46a1914e2aaa34fc8c515591a7645f8aac8d33231c556469791462aaa34ac00104451a4e4528aaa8a23000c28846918492035a16cc2d915550b6e16d8aaa85bf0b7c55542dd85ba2aaa32fc24d0cbd1a3e123806a84f309e4554468b847a00b213bc277155110c6128843082af055c550415182a22a820a6c14d154105560aa8aa08c17092430541b183622a9a0d9c1b3154d0a061408aa884ff09fc554427b84f62aa2336c695154119a63478aa08cc31a5c550465d8d222a8232dc269151d19264618aac894322f4556400980122a4a21dc71d1549100621d8ab0869b10045564341848e147214fc009094109ce12486f70332182c31c8aa6807b00f45544099869a02646398c690bda31aa04cc64906823154139834118aa192404c829f188e30bc19f85d105ca0cec15d85ff066e2f045688bc284e731046228273053d026661580991859196610081e68caf393c2668e50829f053c55046558156029c11346538f3214c42cf465199da1b24677435f86be089a327c6c10641193635b85510d8a08ea2ffc5ff17a90d061a08c5c8beb17d4786464b8bea3c2a324c34118bd0b961728c008ba317446084647954a1d6439046459c060ab470246439a7e1d746a0462d954a2a9c3ab872502f61d3a315ce4f11a63942037caa904f201bc13d46298dae064411d8627800a08d2312cd7b040a35e2311cd4d1a9e34fc6a08d35161a34b230fc747154d09f613e8aa88c132aa41408acf04f9181e50289f88c0b02b424381e68c070c1458c82fe8c030ecc4f845a7919e232c55e458390fa0ef61de8ab0861b0c34196830889a7104408983d6868f19b43398228840b08143e68aa6868707b40ee433d83da077419ac1a30342089a174c333066a0b862a285d6857318fc35942af85d2234c555429b8d021a0c1144299847a134a14bc67d0cee08a214acaa50e4a2d5c39042758c2a1c72060caa70c6e1d5c3a5400b852a180413a8299053a326414d8343067a002c14b82af057231e46348c7b18560b840608c2d18d6160c5ff40c1980a30640608c2d18d6169c60740c1984e30546128c3b189a0304630433d867a30d41a3827118910d0e1a3827106863134631800b18f518061418cc2852b335c66a8601198a0a546634601853a32541b88381069f0a0c660429d869e18041a08c63053a0d0c627460198ee0d0462e8c5518ea31ac5768c6886830a746258c4905c20a7e1428c30853b0a1419e8c36850b0d043008603053a0a7c2ff82848c070b9460146018ba2304a2ffcbd109f62f4a2fecd87000e36222fdcdc1000a370a2fccaa91b9e09946e8449b9cfa126c73f45f7955217dc76f8a0d1dc117de5508edf07f23b822facf090a363c1a2f9cf2904d23caa1a2cf3100123cca1a1c33d18760d142e882af182d0cf61a185f305ca0cf22f9c5d1182917565568db3103a36d20d6c1ad154d174e30e871c8ba330341518c0e8b9f13642cd45cb8476092c11a45c789ba1a622e1c6350d7116ce000825d0b6516fe4388abc8b7b216443184ef0b5e08ec4348abc8b5f219c2d745b3845a088a2d8c7231549131e18e8313098e167a2d7c86d0475169650289f68b2f147c2ad45958ac21364269458f8c820a8c3a281ac8b1b14642c5c55f0ac208a215ac2b51551161e20c8587102e16122c3c3b310b1161620c82288ab720e441f83008ab31adc2a8813d0475155e4b58b6712d9155644f8aaa8aa71c6c55245518d66060435b454f856e0ac411a454d8f8e18e4359454b95520fe401441b5836a2a9a21fc43f156115262bd85478f82175a299c6931541147e18d8aa8831305ec0c486b48a37295455245198bb6141428bc5e70475145605683330605144e1ed83e31575143e40d88c68a1b0c6c18e85a08a1703d40d643b3906e20f411443b187620ecc11a409b8136027c113450986da0dac11343e587ba0f9455d4507955622945b388a68a0b176c0b185d68a070e4c13d450191422aaa213caad118e109c45e44ff8bfa17fc55e44fd935226944d189a7047617dc2fc8abc89cb3b0c4d58ec489c7238c473823a89c31b4455e43f587ea2aa226dc207021e100a0e1cd3f03863502268c5270b35133e31d8228899b237c46c823a899726b44d98abc8993230455644c78a5a2aaa262ccf31a11130e40c84c1918e2d2446044bf91522aaa25ec63b132912ee2d485bb0b3912e677982511de905a60af81690bc512de58381dc884f059c21344b583fe1152259c819132912c6556891d080112be1818b2105fd12b67138e3a849f3a241278e8a893f3c4c24f44ab924a2ab2254cb230881129e3a88aa6894b0d6c21d44a3902e266a237c46f1e39127e2378f1a893b26944d18abc893724ac55644978aca167224ac7c70f821f4422a8aa68927177459d85de88ff24bc27c846888fb157c28e447b8c3208ea23bc6f10c1511c636186c7157911be78b82531e3111b6592830688d713e422f44698bae2d342ec445f8f82158c2eb44558332076a229c66713f911463d28aa4886b05b40d2823a885f1acc5af86b4885b166c5a68598885705bc11d442995421a445af868e884f085411d41bb9a7e06ec6a043b5876a2aaa212c4871561108e21e8ab08843096c12a8226875b099c1d6441f88121aca20ec8bd039a230a20dc6db0dc2)) (q (ReplayFast.packedGroup 6 0x13c442f482f89e22172416c529068110ae55685450c92107421585dc90571d6429e86d2904b24944124829800208a2413caad075e08ec4078698904b151427c85d690472d042d048218a4a0d0240fc967034e25ba406c1db15f60782404c5e11692176a403c5e50a761772402c54106810ff61fe83d69007179c21a48018a621e942cd47ff8cce19fc1a18aa08ff307ac0fb81e08fe32aac11d83af0a5e1a823f7caa70c7e1514530861e8fdb19044ca416b887605ac2d847eb90e621bc55e47e98bca14ac2cf47e787ce2a8430e8a0d12d91ea63d48aa6898f0c6c2f284c68fcb0274050822684731ff411c8aaa8fc7240c484849c8fc3104442c47df93fe27ea27fc7f909fd1f764b6877f021204d433447db95520f9c01d82788cf308a433c82988dcb18dc37247d983321d223ebc7970cc61e423eaca53154919e633c867504511f4e08c82268fa3216442e81c70ab119be337866b04511f3613d8b1504fd1f2629685e50b3d1efe30d823a8f6f25b410789668f6b186c37047b18f2e19c43c847a98a721d64253c4a716ba1b4a3a4c0a30e911e0e0ca80d68eff269c3bbc9a904751dd63388a0513f91dce13080a102590d7e3fb84fe84170d741af41fd83fa082c55d476f84561a523b6c031014204443454769833e0674113476381e21a423a8c36906ce089a3a7caa9046e0fcc13c474d86c61d2e22784448e9307fc0f6810f03cd181e3388606825b00cc096868a8e3715cc1a0470d902a1ab21c2ce991cea0e12381ce531cc51c067178e448c5338bc72046259c12387a310cde11be917f66f08dfa8bf317f42fc45ff9a8a35622fdcd451abd17de68d8d308be7346c69b42f385e63422027c04f19c917566658ce48ba3013c66f45cb9996337a1c1c3530c4a382a1a9c33b0bf637da19dc5cb06760d4c1c18daa8b9717546f1433b8b8e0cec3808d708b8f170c3108d5a8b870dd42ff8d4686eb0d442fb8d3286a30d442f98d1c86a30bcc2e88d0a85e70adc1ba8cf4856f013c1a88ce08507091c009839505e5013e1a48283199900b6007800d047a013c210802c85630adc43588750562172a248c6cf031a18a223bc675049218ec30a847688b3124422c4285850a1c6a172c28518b20b942e38c7086930a141a485c318b517d638185f4897312e438647478e061c323a2cebf1da11d0e7608ece8e833afc767473f9d3e3ac239ece9f1d5d1cee736838e8e73392c72f47359c9a3972399ce4b1cb91cc67138e3c8e5f380470a472d9c02385a395c37f1bd90bee6b282fa8e53359c17d47259a7a3542391cd3d1aa51c866888d268017002c680471f801633fa38dcc5906910a1638d828518651c6e6178c46868b3c841a243819e3e0d121b8cf211e490d3e78f8f248133026467443378132339a005c099001633aa14ec337199d026638d834f07020dc404c829d192d1c6e19b8cd28e1f0cdc66843459e460d12237cf1508dd17d678285f48e1b3c0c2fa464b9e02192a383ceff0c9512e676e84b88e073b6c25c45bf9db216fa2caced70b7d126e76a8594871f39ec1c743879cf20e1a127ce77049e126c741424f849e3a3a312cdf30bf717546ef437f9b620dfa1becdaf06f90dbe6d6836e8bf336a41a945d5870617e42fd8da70baa36da2fdc5fb1b8917e62fc8dd285f735dc17d434b9aea0d2a19fcd73067d17f66b7833a87071c041c185fd1ada18946be45fd8bfa362a380cd570c43350c2ffcd2f0bef34642f9cd070ba333c41baccdd06a30a0c664434998de0b92141c5c705060dd41a88c8f18da0d22141c2831975171e62b85c3985e310a15dcbc305750e465e082ba868b0e441a285f31e5d0d161a28f3687230e442e185f31e59170e1a28f34897312e477885f71dcd12e625c8efa8b7f16fc77785f71dc916fe25c8ef88b2b165477685f71dc5165625c8ef6871f0e3c24d8e86871f093c7494387870e126c7424387849e3a421c2c38509363a021c2c24f1d190dfe1bf83850baa36fa1c2c5fb1b990dfe2fc8dda86fb0df41bf85d51b790dfe2fd8dca86fb17e46ec436f86de0df42ea8dba86fb17ec6e4436f8bf2375a1a9c35306de17546dc436f8bf6371a1a9c5f91ba90bee17d83530c4a36121a9c5fd1b250d2e1c7834b0c4a360a1a5c5fd1b210cfe1c3833f0c4a360219fc5fd1b1d0cee1c2833b0c4a35fa19dc5fd1b190cde19b837f0132324c1b74337850632fa172c2e506fa0d4c1a58c9085cb0a0c65e42bb867e1744172833b05760cdc2ff45238c422a9228ec9271559143e3aa87590eb61d5c2de8811047613bc42e85af0b7d13861a383b3045213d42ca4465919e232c27083ae824b119428740d78492049407880d689ff000441a88170fe113f612385230a390d6636085c2812309241ac80dd01ad020e55086c50b8d01ae1238091010601aa1abc9a3134a13fc27e4223800208b41ab82228dff092409180f301ad13462b484d088fb091c23e46fd940227da188c31115410efe1df8ab08def16745a185a28abb077457e81e0810b2a943928b450e4500be01782a301091106297824b0ed223942ae443d95621104592843c883b107455646f588822ac221cc4391561110e2218ab08dcb1d3c55346e38e422a92370c71f15491b4e3a68aa68d7b1d245534007800e1f7216bc2d715551ab600087f08d4f0944523425384a6) (q (ReplayFast.packedGroup 6 0xbac556862b155526ee72a824f937639941274a2f8b3e2ce42d046c38d8a1b0a516c6fb0df208a2515c1ab04750bae72782eb1ca10bd653082f49453293432d42b59c060ad47024a278fee1ab2512ce051c060acc55447039c062c7c70243858e060e12511c8410535217648f84f910b9288648388fe8787206c1e141579542055c5698154943f19dc4fc48218dda150c41045258ad614943768a12943b045c08d822694370a5c4f84a198c3a28144b34a1796ca154a132c2651551239e69a8d488387239c55541bb838606ec55d4a15910622141144a13910a150c1a048d3858a08ac12a88d28c47353c3118d2b1a6928460f18add03b5026e113809b0d15199627b866509b20a62507cd3f131235024fecaa103da05424f3caa904fa2c4c13d49e593723aaa3f6c7ed0d210b6e58982da93c714b411d40e1954a03740708aa10f2e10ea4f0c6410d211b2636486b6847308e455449df95560b7c56b82d893bb03c40d6461f8f7a187a4edc7990a62166a4e7caa107ce273a4e9c96916aa25ba4e7c03b029d140e55482590a0527360c186b89397206435649c9818208ea377c483072d0f666f88e0f1bba18820cdc6ef03362a9a172c7b905c906461ec83fc831b33b4677818d032208d228bc5e50a2d271e2ed8b470bbd271627c85da93872a8430e8a050cb91f5e3e087d6894b2ac422784a49383159c2cf49bf806a046c0a74939955209dc58d827e8e77093411d470f9556239434b45f59dd617d22fcc9390e750e1674b89390709126e775849a849f24e4127439187221c3a19dc8930bf10aee1c8889305760cec6fd436f91260dba2e1c3910576170c6af437d91260df2395c8930e550cde1c88336853b0e4414e404f85760e440274099872202621a9c39111260aec1a9437587220aec1ba438385760e4444983831c3d174615d83910ba1171e1c882bb0b8d26f615d83910b863562179c39105760bca15bc39105760ada1a4c39105760d22138c391057609c21a8c39105760d4469b472180161c823a3ceeb0e8d12e677584b88b7f3bac2df45959dd6165239fce970e7d1cf674b873c870f24e41c3438f927239bc1c749bb9d2e3a6a4dcce971d3926de2b4856d045126ce07a869093631e644bc4027829e009c0aa49ad8246049c113499981ee06ca4cbc1e315d20792097c12f0262089a4c7c6231a2a347a4c6c9ff14062af24c5c0d309da14624bbcaa101061374362897693131dac3b3823a930f2a9437489858eb20a524bdc23b0efe20444cd49798f8219ec3c8497796aa14ca4bace0305623812473c90711cd25ce27c885892cb2aa4155803704fd258612e8263044d257e29e84c892bb045c1a1495b98d617b463449599856159c6164951825225260ff81e28c932ab446881630c91251e3fd823a928b2a8426c87a50cb9250e15d8391056e1314328494184f624fe15382a9157522b648c88fe89cf22b455644d789ce135c14c493d80760fcc0ac46bd8d7a2d9430f46ef8dde2a9249bc79715491c7e3fb896680170e4438f893d19b224ec49b800a927b0cdc005493b82fe33121c8cc8b0a46323215dc93b0576137c1c8493b95422aa41c8803f0575224e4498aa8927339cc1938e70926f0a7404c45758aea14fc1a04935823a24ce20383d692631944663492f81462202496c11b0061071e0e382110d3d24ae10681c50d3d136e094812b13e5025604a84da924f08a414b85798af213cc14c41d183a22672139c2290c2a0a5c552822904e5245e18b830a922b15d42bc8228921f29d40044415845218f420a424589ee0912415c82b154d091634a88d3048a2162481caa104520d1c3098872806300c43454105820a04d42ec40f981f203bc2eb49018bba040c2eb42dd85c614c416e48ed8bce04542d048eb96821672474c5e90bd62af23fecaab0ffa239e298850091cb2d0c25f48d78422074c34b47b591ae2d043da48e3847613bc28c48e189f20a5c3e848dd8bca14e42ee48d988120f5a3dacaa50eae1ed246bcaa50eae186c2d84823903626822d4c4f910b112ee2d485bb104612ea0d2c43b034a1b8a469c2410d290c9e46983271551234e4878aaa918f00d434548c5827604542cc48c38a8a11a2460c1830d6907460e889948be3111c22245ef8be217bc55e48bf8a8a1d4a040c463088901b6040806c911b07fc44646c38d8208ea0b3c4a111161a640b3823a85cb1b0c35b42858a8a1282138c28504e20b9244dc1ed11362a9245ecde51bf11b7e67686df19dd05fe676817f19dd22c655683af09820d34409853b047513062608aac915b234429d864890af3a9c75b466d90ae19b2455cced0dae33ba454cd171a3d138e72784e31ca1057e0b3815f0d25229e36981830c3d065e0ca8197044d22960fd81de914721745b4885e914333b43678cee913f1a640b384a08c1b1834305489d8c7e0ae408286ba912f1d5444b46e5954e1d5c372489b8c3a2a8244cc1a70b61225e3ad8abc912b391c72c406d80da1a3a449cda304723692448c207111b04a40ed476d80a21db2121c2430d29222e556880f0d320844431488784021152440c317060121ce32e810b0cc121be5008a07157921861a389f290af2d4c299484d9036218a157c2af0469136e0f684da90931d6411d48458eb21a8a41fc305163a0c02419cd1f1a6920be4178b691063) (ReplayFast.packedGroup 6 0x1d225b8c4ed0dae2b8a2fdc5fb067d09de58b827696df2a8406e83f3029d2dae5028afa96d30e4c3e640eb81d603643484b6795520fcc13b4b618e0637c25afcaad1e1e298c7884b5b9c322d6c70c8aad10fa386a5adcaab0586386a311cd3b0c4522660d788988ebb1d740e08aa696b31c5c329859b086b042421a4b55887610d43714b5381f603bc55489f307e609f25a6c0dd0ec52d2e5558877120e1a4a5a3cd03033634124c7caa71a5a34e44c74b459562113c15f84009687028c18d8300894b2ac424182bf0949228e06384f711452bfe5588aff08710c1e18d83069683037c0698aad1026267c3bf4b3f85160a0259cc0390556279a281c0390a0520ee4f28eba906b20d441d8228966f2cc413c4b35934e25ba3e9c1210fa517fe2ff833a966705cc1144b3189be00fc5504b29807e166a4e9c9a713a52c9e69f81bf1a81239e0e08d151a82347c4734b21840202b44064b1f8426216a10acaad1026267c10a84c0963b048c09383b696370ccc04b8302921f248448743078666025c183492f890e24ba58ccaad09922de434e4b138452285435648a38766228a588c2cd05fd2c3e4ac8c5512b60ada1a4c95906912c366908d35159d07160e2820f133d2c2e27c892510c92c1e4d88dfc960b113c1ad84a51612110a57fcb29087d2bf637886f304510d264ad834891670ebc45788b312012bee4fc8b7313ed21863d6877110c12be61848ae9060d1bfe3a886fe8c171a043054af793362db44ce410589da106435b82290a82041257acaa70f8e1fba579c5a10b3e28bc01f87ad029d0c6618783188a9f380c2a78e0495e30cfc6a48d5c95df380c39d8e0495db01540d649a18c7e2682048c0f501210cfe449833e8677224c19d434b91260d2a394c8930e510bee44982fa86a7224c1a9438391260e0a575c61b0a2d2b9e55484f90b52219412b82ad05012b065608aa895c719ec3e086b680b70c94555405980b601640aa40b391fa02cc1804ae195520afc189855a95bf07fc0ed40ab815601343454add955a0eec1954adb95622ab449283bd08720eec40d8aa30a820ecc31d899495b302b42b3882495ab11341344041890a2b52015c02b008206b2066c5630f321e42065c0cd019613e454748a99a9a188c32188a895af26245524ad592a22b7444646e799da1b9c6774ad19c0621d47024acf9a9634542fb4a2b90e628ac33048258f8e2092566c4f710b10fa61f48aa8904f2ab410282011136201c4134acb89ce209a564c4f10d8a1ada4f1c9e315552b1e361861d05cd2b162a085d693c7278c1da4a8389e62a0a544caab119a2a22561c77f1026267a29bc12b096913f629b84fc95830fe45028aa0957f2a0459c87c8912735ac3d68d688133224c04c8ab919c5026604c8cfa957333b46778b0519b12ade2418881857e220255ac9a915561dfc29683b495671514480487195421e5c4e14573845a09e2293c87110b505f62b98577045105e60be817915750d062938340955f2af43ad8a4b0dc52a8e55684a116ea1a7247cc8f904ca0c0254fc9fb16c227c254ec33514661a4254dccc70baa2a8467b8cf902fe33642e54a99814607b425b4a97840a13e435b44b7896e077a54ac69315270c745544a8584ae2a12548ca5d00110f761ee83fc951f0a5c3594a8d89f22a0a369c20503fe1b4a360caa10d821864330481d903a2ab2545c63f132927ce4f9829895131fec3874a87955a0ebc11d88130d3119961d9866486330c6455d4a8586260c22541c7c705712a0629685e50b41230e49288c2949b012c4c549f3807e2aa2430c1dd15c6078a392ca0510c1094e52482528e471c943918d3f1a8234e46968b0d1a5526e624285090871250642189f28e7f294c552438f9552144c4a0436f871e1cfa19fc33f06dd0cde19b8cfa9127026467e473f93721cfa1bfc9b91d590df61be889306fe37ba50dc37d1bd526c61be8de8870f39ac1c3498b815e29323d6c7ad154925a60688968925b03240628843143523962b189b0913703444c541f383da07cc44d865c8f6b1ed455247ff8cf61ffa1fac3df07e60fd4550867113f11f6624387d88fcf0f7c3f3471b8de614a438d412d84ce04b2141c00d0505115e28d8456882b033420a4031809a00c2469c36711a51cee435854f10ea1cea29ac09f1259148637685210a6a0d0246bc1d31556084447288d68cd71bc4309866b0c151f363e68aa886bf21fc1af4a7f8912146c21f45d587221752201c2050f7a100a509c6ed142529f610282010d7b1af455343ef90862104114427384e62a921f5c3ef07d62aea53cc07b157529be058830094db2ac4242840094d7184c21d4a699cd20e1a533c4f90d65297e556887b0a820d3252bc0510d15295611482970c721bac51f4a4d8162089a523cab1090e20fc20080b11465291626f827894870cc4240830892d31dfc30d896894832a8426c89c2947f18543054a3d90f220645134a3b8b5220544704a3994a2196a44ec813113a08ea51bc205101902060cc8080946b10541144a3386c20d8c113474d8e961d341b08226942f2a9450b843a944b135414c4a138a52284a39ec333061516361148205040207fc27982970aa2163220ac0cb018e1bac20a40a5814a02a411345f98bf21cf2018c093022200c215aca25056a2aea518c2b705e613140bf8cd885d7)))) (q (q (ReplayFast.packedGroup 6 0xeec40e8289007e20e455184bb10b1222e4c580ad00020b2434a84010872111c22580bb17322e8c44581e9132d222e10281f903ee2a9c37586ed0c7e222c1144ba395522d7c5cfc31905012e661e683cb079e0f441ee8aad103a16a44128adb154d2d7e03d8b5e96cb148c40681dd0186017c3d6814103de24f453cc27904fa01e453c493d954a1d6c5538a1714a5056e0ad8aac80fb14c4554807d00f60a0440783270f5a0bbe49e815502b2137c400415b879a0f141e5819b01160a845528a530a622aa41e783d102b60e0c5cc83c507960f345528a5302b614c40cd8aa9079e159c05882ef0f5a07bc0f4880f00f62d943ad80e905da0c6405d843896cb2a9c5b282f4973320340ee80c300be1eb40f78b5b04fa0a0401f832708592d6e03d8b5a96bf0c6455d80770611022e55884470712022c37a4b5b86322aec03b830285eb2a9c2a287c705e903a603d8ab107960f3c1e883cd0eb628c44928b47157602f42028309076e13e440d869101d2216c15881a6968f249415984f91036216a518c40d127d1d6e558844708ba1bd2177c3c507960f341508aa514a6056c0cd8aa915620f440f180c30eb607dc5a387a502aa01f45188205015a159c1e283cf05022494403889b05dd2d1e1e683cf078a0f2c552875b03ee030c2b3853103362aa4558880f00f628c41e783c50ace2a94529815b0a62203c3ad8383155209e401f86f70bca179c1774af3888e112c55d4a3185da28c23adcaa715b10bd655382f485df081405680b1033607fc3ad820503360f2c1e283cf07a20f344f782ef124a13e451d813f08d11d6e3ad83cb078a0f3c1e883cd05dd1d6e49284f90d661f442348173027e0eca177cab112660a2c18483b70d22190457b877e82b70f341e283cb05422a940cd83cf07a22d1c4f68a7114ea241c2988aa915620e0c5a288fd1696233c1778907155214c457982f104f223a401f88010b361eb40f1815502b61b6454b42ef901a0774061805f0f5a1d6c177859a968f241c1e683c507960a84552853103360f3c1e88b4710ee241c2b3891d107223fa5a3c80d03ba030c02f87ad16530e0c5548ab10aca10b43ad82ef966201ec13c82ef14630c642238400939f2aa41c1859b172e2cc4189827892b3053c4e78b2892872d1c4ac8a3091272d1c4ac89428c4b2d6c31242bb968e256444982ba8b8725645a385c28e632d6c39844ad96b612b2027c959009d0dd64ac8b4706e917464ac85d08b8f25645a385c6937b25645a389bc85e725645a382f2856f256415b427192b209c2262cb4709890d465a3895906a11c865a3872080172d1c0058d111a5111be5af846e893f2d7c24f4b9196b6388a5c4cb471a1d2e065a38d0c96a72d6c71248c596621a340a748ad95522e7c140480f85020c9c3adcaa907062ca413e4755907222b2316c5310f3216f4084859a8b7b2aa43cc865317121bda150c2a1155a18b45538879118a2a943cc85310dd20a543ad87550eb21d5c43d829b079e0e0c3748799078a0f3c2b1892517161ef4407879113d629dc53985bc8c5b0f341e58ab105420b34268851b154a14c43cc8b53034a2ab431683cf07062ab41e283cf1716203c2d489eb11c92d4e556862d05422a9443c8afd107a206c3f5c92509ea2162316cab1079a0f2c15082cd09a22a9429887990a3618b455883cd05420b341e5819b08720eec552887915fa21ec14d83cf07060f2c1e283cd09a60f444998b99168118b60d283cf07960f141e683d112660e0c55883cb078a0f3c1e68b8b0332204c21c83bb133e269a150cb8105422ab45538aa50a6218b41e787ea918b2a94298862c904323141d7823b03a61a823f5c7bb0cf62a9437485310f32294c14a843b0eaa1d6c30a89b710421e4452a83b316a629dc53987eb114518b65538aa50dd21e641e583c5079e0f441e684d3126619ec3dd8a610c5a20ac44e8a8a9613298440d899e89a32ac42218b0908010a865c88aad0542206c5588b81154a1e6426885a8974306941da4b9b85da09e2268c3cf07062aa41e2829304fa0a0433d8035007e0c9c1db84d104922e6a5c9c2c116a92dfe3e0888b89e62a3a150caa50f322ab45c8881b154a14c445683cd15622c141e7838307960f141508aad17022e445c9881b154a14c41e68ab1160a0f3c1e583c503361bcc3788afd08020a6c4db851b16a613dc5bf89f304f20c9c1da8b828543222c55482a10526158c1848b9f04f9222e4458b090886146c0d28ba091172a9429884010a3606945568aff14c6222a572c30115ca0c225d0c9251716235c4314b9f864e2ca2445caad124a222c5c54b9d89ea24943f04b9b85262d4a5ccc7c109e615445c54b9785822d625cac333015a0bfa5c9c3cd15620f2c0cc83bc97232e044f5883d154a2bf44724b8f8c6a26a457b48498eae21225c6c03500592e2e29887991552158c28b85a30ca62e265988b87864e09e25c2c0dd0d212de65538a61151502ae01a80aa8b932ab449287e109de2dec1d785c90699069e5bc8553034e05ec57b45a9924a16a25c1c63516f2266c0d38552970320dc40b8a2696ff0a4c43a8830915b241c53d857111592df653d85710f212dee2b18925100e238a5bcc183035e266a5bbc39915592d4e11489b709ee2d4c33c438395520c6c3ed4353968e2d6c4ac83530c4a2d841c14749832e) (q (ReplayFast.packedGroup 6 0xeec4458289171e02dc23e840d1026269c4cf440d971e145c0fc87ad03c608142c68879081a28f223ec54110f611f205bca530a620f141e788e50f3227540fc88f50a2d02d605b80b4926313144988942933b24a4004475590ee1d5217ac0d301be0bd2471c8dd11c5258e06988e2816b02d40a7493d81a2035417a458d840a08a42c684f30e0923d63fd8b348d5b1fdc40b86ac916f2e3c452ca8913c51b5e3fb8500881b0fbc554840d064e0c4c3ac46cf8d9e1b5c11d47d1835227323b8c7d102e6032a05dc0bb14a62a92345c7c116f507e63458aa881772ac41e583cd03f20b343b880bb03360f2c1e68ab103f20b342b3877108722ab443c83bb171e2d0405688a481772a9429880ba914b05743e08517114a08ec29d88070bc222d42798b331329229644d84ed116e1782412c15d10f20eec40d832b133e05cc3bf839907660e7a3f6c0df01aa145c2f08b3d11b91dc60cd83bd154e2b6455641f983f214c4552475995122e3c4f1870b8a2e226c27687059692178218cc3b30276040c18c881710bd0f763ac83bb065605cc1d98a3d04520e7e27583198536289411442f58efe267c4ce88110c6e08ea0fccab10336159c1e283cf07a20f3405180ad01622a940fc82f5014602b455281f90f0a1dc438587791562159c1e283cf079a22942de880f064e241c2f2873b06120afc5568a89171e2e2a17ac2f5154a02b405880a31562066c2b383cb078a0f3c1e883cd080e0e7c1248783057e2ab45448825154e118c3f680f50a461f4410281e303661eb40a085530be2179c4c442f5955202ec15f82ed076e2ab4544828104922e3c28b868b0f5a078c10282930fa102ee1e583c5079e0f441e688f5033610e405d82f5064e241c140828b15f10bd60cd8401087202245588aad07ba028c0cd8567171e0eec5a08517138216843d687050632078c0fb82f491eb066c445caad00fa206c5538adb0b511f4649284f90bae04fc282c3b30a091e0e1de87d08e171ba4553819b0ace0f141e783cd10ba0efc176827883f32a940588ab103360f2c1e283cf07a20f34445870b064e241c1408279155207e41db807d0f0507e60fc840f080210e40448b5f03de254403e8aa68e170f341e8819b03f200fc1e283cb079e236420783ff0162028c55885670e160bb41db807d0f0609e2385c19b080210e40448319033610b42d08a810f5a1c2c2f38951073a08ec3bf8aa70c6e23d23c1caa70f0605044a8431995520c6459b48f594ca2672479cd3f1a911cee28e828b09f211fc20c873a873f02c4558898b076e10e41cf86949183145c2cf485d8cf61bc437983b3155a017c42e8afc914b1ba455383cf078a159c2de87991552066c1e6862d0b362cc413c82ed06262a541df82c102de2ab411d8b8e91172a9437986f107662ab440d8a3d173a2bf242ec815144d20c6530832a826b040c09a86b68fdb2ac41df89b3076d1f465568825154d1d6640d83bb156a267a39dc13f07661f420c4c1890aa606a446047078352154a345c6f7166217c2282c4f9124a141451d45f1970e167a25dc7ab0f422af2223caa9034a203c158801f0e7510d600088190fda262a206cb3f06110a26124863b0512262a1c6caa907ba10345188b9e871311742f842ef8f5a1bda150c1e903ee078a03ec07d15590a46556881b0b5107e60f481f903c50a264ca881d0d29070e3fb81c282c321ac11d40e983d207e40ef403f956200fc0cc80e9154d01de554831915760a0403b830a82b707a445240e9955a01f640d807c81872aa401a868b052209f2045c7590eae225c434823a80fb2ab4492807b8a8a29845514061827620c202fc4f713e500fe1e682a1007e0f440ee87ad02b62a9429883c507960f3c5b28a530876022c0f7880d00be030c5548b4500c20f2c1e682a1007e2a9429883d103ba1eb41e283cf101a017c0618907165101865ad8281064e258c280855516ea2ab201fc15b05420f441e6803f03d2078c10281f70fde2ab201fc2a1007e02c42b3815b15522ac41e583c5079e0f441e680610f5a07bc5528531101e01ec05d843515fe0e8c19383b7155a03740748af480f71eb45528531101e01ec554807d0a46050449e831904f101f65528531101e01ec554808b14622aec5568b4680c30a8401f80b1015a159c55883cb078a0f3c1e883cd03c6030c03080dd13160edc34a84011732111c2258ba280c30a841e883cd03c6030c102803f015a02c41e583cf0ace056c5548ab1078a022c552853100fa0c64140806108962d7c51882cd076e2ab41248691124a20140b08807051101861e683c507962ac41e8838914da1bd45568b2f071a0edc1dd869100c10a261d98a3a80c319044ce403f85420f341e883c50796056c2b38907051207a40f181f7154e018455483cf07062d1417c82f1080209e428d803f154a14c417785a10a460374370898b0eae1a5428b881d058223d44798ae6886b2ac406180bb1422078c57f86f5154a1eb4166851b089e14c42cf859b052a0b0421a843a85671c1c24f428995522ac41e583c5079e0f3417c82f1080210e41408447089602ec03d8a3110722aec159885c82b72ac415083cb078a0f3c1e883cd0336056c06e8aa50a622d942b3888b155a066c483815b154a037448e8aa915620f2c1e283cf079a0e0c17c898b05e210e434a828104f2) (ReplayFast.packedGroup 6 0x2d7417a413f99b20bfa05bc51d052e13e43e3847f0a9a14e41d988e0816b0bd447140778212167a02fc32f061e0c0a01fc07d156202d455682cd00ee017c01f83d1079a2a9c0d38077155a017c5a7813f016e1cfc552853104e9069e25b8aa50f5a14c4529855f0ac210ec30a83b3017608a209fc077169e15a402f83b3154a04d629880fd94a609d205bc56d016e26da05ac07d00ee2ac401f83cb078a0f3c1e883cd154e02d40cc80fc816f0e6405d40b589a22ac40cc8439011202d203bc05f156200fc1e883cd00ee2a942988a53016e0afc1668aad1512091403e8aa6816f02dc09a8aa7051600fc03b80b7026a2a9c1e68ab1154a017c1e583cf07a204fc3d681dd034e2ab209fc0b7026a2a9c5528a530a62017c1e283cf0876191c30a8aad027e031422388a2851718fc4188aac848b221c22a84b7040a1eb425584f9034a14620e4c327120e0c020d3c147124a04fc11e883d048a0cd20a3c6770c7228fa09fc39901860ecc09f413595620f2c1e6819901fb2b6c14840b7816e017c5568af4816f0f441e683cb079e0f1401f8ab100ee2a94529853100be2a640cc84b705421eb40f781a503f2145c1c6845d08720afc1668a89155901de02f8ab1007e0f141e783cd016e0afc1668aad0eaa2a9403b853114a61e6414a8a8908760e0c4e785bd064e2d5408183030276147440d885a81d30ecc07440c38a860d0205bc05f007e0f141e783d1079a02dc552853114a61e6421d85230c3a19ec06180b703322ac2061caa70f762df40e48301064e256455440b7816e01f455340b787960f3420084390a3600fc02f8ab1079e0efc556881b0eaa0eec180899f064e269c55285310f320a5421d838316b101de01f83c5079e0f34552853114a61e64407829508760a2c03b89cf064e0c0a03bc79914a614c41e783c5120e273a02fcab1007e0f441e6819b016e017c0a3807701fa0afc1668aad1036030c3c3805e81870d0c40681dd154a08143d6853114a6069c5548aad059a0afc01f83c5079e0f4414980c3050209f41db83271662092445b859907660c6409a41a796f2081440d83d1079a221c2d481a713de13e420c42ff8ba224c20d3c3c5079e0f342b2858b0fee28f4280870f13de0c9c46882810e760c0a0adc3af0a5a141a07ec07700be051c0cd8ab1007e0f2c1e283cf07a20f342008439011202d4556881b077626540b983b30b5102d62b181dd03de07a41c6407780be051c05b819b156200fc1e583d1079a01dc1668aad154a14c452980b5101a077410287ad02b6221c55386eb142e0ecc2918319027e08f407e83b713c2107a0adc407095613e4234853b147627bc1d98173083d04fe05d8a54816b051c2b686f115fa0ecc05d4077880a0fec02f819b156200fc1e583c5079e0f441e68439077e116c5538aad016a07740f781e900ed02d62b686f90732069a02fcab100be02d415f82cd155a0f3c5528383171e294c5448531033600fc1e283d1079a04fc1c18b8a827f07743d6851703f102d602f8aa503362ac401f83cb079e0f342008439016a022455683cb07a20f341e7819b007e0f1409f83bb16822e3c1e783c507062e2a09fc1dd03de07a41c640b5955a066c21c8ab1171e0eec09f881b016a2a2c4068aa7124a209a02fcaa514a614c405b819b156200fc1e283cf07a20f34203815b057e0b34556838300be0f3c5528ab1007e02dc298815b057e0b341c18aad14a60f1433d879910ba09e41938a950c5a14041d787f70c362bf417f855280bf20340ee82050f5a1dc410081f9154e1bac3768a170766186c18c8135075e1c3c54a87f704f2017c52a431981760a5a17fc4f70fa1056e20283fb154a066c1e583c5079e0f441e6840108720efc3c18089154e1ba40ee815b03de01da0d3c6f90df60ecc51680ba82c70c9c483830282bb07dc0f3413f82ba206c43b83bb06560bfc0b9851d07662b341cc40e98fee1c3205dc7f70e1902de558803f07a20f3455280b701d20b3405d813e81d302dc55283c507960f3c1e883cd033600fc2008439011203a4378856d16ee02ea074c40f07fe077407481ef00ed02ee0a386f107661ab44db40b787a20f34558803f016e04fc1e78aa5057e0b341c18aa908220f141e583d1079a2364556881b14a62a24298819b0dd21bc437987990b7a2a9c1d981a7017617242a980ab0a46035c1db40b7878a0f2c1e783d1079a23640cd8ab1007e100421c808902c602d405b8aac82c70f141e783d1079a103c1ff819b007e077407481ef00ed04fe25a807d154d02ee18c816d047502d60cd8401155a1d5405a82d3060102de0ae82cd078a0f2c1e783d1079a23643aa881b104a0eec17f8301132a14b428e817315460ecc1cc81630fc22aa4077850c816b206c3aa819b15620bfc180840108721474193851b07760f7409f8aa2807f02dc05d8567007e0f2c1e283cf07a20f3455882c9057e0b345568aa50a62294c4028a89016a1eb43cc80ad0162262c19a824903c60814206850512661fbc3ac8b8f0b2610d42c685230fee28f44eb8966881b254420640b5954a294c2988567052a10ec40185230c3a02d40fc4435815a159c102858d0fee10d4459870e881b01f455342898eba08d205bc03f154a02ec05b807d154d02de05680a31562294c298856707960f141e783d1079a066421c83bf155a))) (q (ReplayFast.packedGroup 6 0x265615f831315c9172616482cb131617224a4c3b707791be652988a48c5f043c4a44505812e14141804611954a1bc407e460b8df21844317860a918713e43e388c28e37298440d89948413067c10443a991a21a7a074c68101d20a6a104caa704120ea21f8cd2d154e1c6c1f88ace88d70a8c23549e381aa033c4f140c38ad2030a4d5cec313563b124fecced0d9e33ba4fbc3b70c05278630d865e8e272aac3898b96873f15b4062839e863b241c18e49cf802e004c54e46ff8342004c37f4729819203145bf44df8de2137a1bec72906f90bee17d837c8e571ca4395446f85f61caa1b8c46f06e10d3e237834e8e632d4c39849cd96a638e24e3cb531c6d0cde19b8b88813302645c4434b9ac60d2a4dcccf9170120864108aaa8f0f1e1c558496993722ac2493c3ef124d02ee43c80ba8777031c1dd48c596722aa21fcc3f91189257e5828ab0921f118c56e40b3891e02ca46cc0d512d11bae0ff8a96895f1eac4af447386c612ba0fac47303e9051e375814690c31f3c4874427833621820d5c1ab084d09a608d82688677236419d49c1833219624dfc2bf062e20fa30fcaa70a8a187a4decaf702e2155a4d7c9330157098c05540fd81fa2a92416c543105925c657b899f14c6163a2dac9bd06750c1e12b831b060e2c9458d4111947a0a6a055c111015516ae2da87c50b56169c1a6495f921a28e24acc61b0e3924ce1658932927b1eec236c6e90f21010e0d680430365116e52d845a863b0c74236816292670edc51984ae82c3058424c48ad915a09f229fc53f161911f6301847d15fd24c61278e55105f38fc7214499875e1dfc24c823a80c3018441781150b45239e3e083cc8e17034c38545c3857e0ca2065c63b01950cfe2e1833e8303206c0c047058a8a298446e85dd12021dfc57b899f0c6e204c28b46a38a761a8a28cc5170e0a1462471ca3309a1131626285f28a2b095c28a431981aa0c62470c2010332203246ccd15137922de15f8a848d6713cc359486b890e21aa2d4c3b30b51228e41c85a89117210451e486b83322c8242eca6110322a2a418c5410925126640987fb093116a640d85a890532a9c53085450f8e18fc35e482795362e02412ce0f1721196650e86588a7f20146a440b78a7e02da23fc7c708fd0fc6262800511ce063218fc84310822952134c0a9171907d61f8844b063e07d4134410d821a2d3240bc51b089e2e4a372c7a90dca08ea407caaf154920163218d2c900716cc4c547599052262a2e4ca1d03b90a262e487590b0d06fe69f8d41037e0a223f7c9a71022267a257c10d095d1efe3df85568fdb2ac40cc848715fd1fae07280d301be25ea38dcd2d1a922b3c38d8a0e838334fc6a08a0f038206fc31347e19a7e35040e081bf07251f4641c89f08f870dfc75d47a19662166a0f4c1e903cd1e1e5198b448ad715ac2b78244825b1bac0964783946616ca3b8c8a112e91d767018e0515a205823acc2970e77205c4b9471b91561312386c4ef138d1c0e4d788e880ef01dc2cd41f98a6217a43d081f887b32e4438183d88df735841a546c1955200ec167466599ee2e02326c1170121192e7068b908c8f00ec4fe463985fa1dfa316c5cb098915d637685748c4b27dc5b189fa8c1f131469045e1898a17da24fc5390fd9126e24d864b093d174e3108aef0c49161614b85848b9320dc1d9863b151d171e7068b911c65057e2f2815f0bc116666768cef031a092c3674593937e2a822c6cd5d067d00e65548039055609f22c5caa905022b4c13f454d8b8e0cea299cec313563b12096c63d147d024e0268093025914360be822909ea0a62282c031076d137e30786310c1512be0ce8b4c895718ec335445194a2292c55e43d184520f3e2a0871a879b141427c892515890f2e3108624878b1bac37682288633033c55683af0a7612c2167caa9063609e213ac7fb12e109ce18184af152906061d987ea82a72a9452985d2807f06042b1803e817334fc3ae8d40807f2ab41e683c507962ac413a82cd07a20f3c01f81810ace054c43c887706022c4405e8aa10cce2a942988ab108a20b3c4e18a4104e62a9c26f81db03ba100421c81f70172022453c4275955a0f3401f8aa108a20f3c1e283cb1542199c5528531059e294c4e18aa7063209d4522447d8a3a049222dc7c30011111e408885a886b13742f386f6816b24f405a441f9542199c50286c0881b2ab44928aca880f193c11d84ed0c99060601f8aa103021e9455244058a3a058a0c0c18100fa2a9a0c0c18103322ac21eec81110d6216a1ddc0c50cc9060601f8181078a0f3c1938aa1148a2a94550866713850cbe1d7834c83032ab401f832f154a14c455883bb059a0afc0c043bb807e0cbc55883cb078a0f3c1e6843908020eec28d83dc87f7204c26043dd9542199c5528531140a18744e182e70aa62d0452284df0d862aa418d816d0be10e360e98554865f2a94298803f15420b3c01f8aa5079e0f141e68aa7077e2ac41e5846307460b3437a8b23155a0c6655086670a622814360897713860ebc54a8a4485ff145c37b42f5955a23444af40c38df6030a169ca59157906065508667140a25dc0c041c78a82071a0c0c507075e2a844d4861915ee060417342cf954a294c149c61d142d0a46056888685172a8436284dd0a6509d616782d309a109165528a54834f) (q (ReplayFast.packedGroup 6 0x13ae2758298969b039c2698aa0968f007c4ba43c384ae0f0a512caa910b2219414c82ad16c9093e1278a251cad02ee41b80ba947b2ac451e843e9667199c57d4b25954219bc32e4a8b857e2a2a581caab0ae2241c3cc853116fe194a20cc4f908312b462d1894396622aa209fc349027d224e44989431541298e5318aac952b2a5411c82788e33159448e84928cf308a42798678866f1eb43cc81dc853b0cdc6768099053a331c6628b0319dd16ae3788ad085ff0bfc550451384b2144a0dbc1b70b551c4e38c8712900b2014552477584ae2cca1a8ca7b0ee90cfe19f82f385e60d4216dc01105b52b6e1798b4c810b02145504acb81ca2b2a2e4cb250b9106060628180873f03241cf49e3818a0602416c11d168d0f6e12c83da81b7003c06d44d384b2134a3b6c87b10590dc637483708953037c4f142c7956212a421c406b858e01aa108c255042109b6136876c818721ec06143cf90f60f3a37fc00f0dfd0abe1578e4e904f2b6c41342a183320a825c4c48304c2265200ec01d0032063200fc023003e06325c3c6670b491cf62f4873c9703065c4464b7f80ee2e4a5bcc19b0a3610025b1c4710d4d2bb65b18aaa80af015c5764285955a2984142462d849a195a30cc61905cd04fe09f862c93bb2a9c0ff89dc88f7281423d4b7788d214ec2ac4b6b84720b5a157ce5105d60aba561c0df01a62b0a2bbc517047614ec2ef454789e615dc2a34b65966209ea5b1c22b05ad270e55087a513852d7e245826b17292d761f389e696b72814550803b155125de550879d0cc625da120c335014a2242035c07100d5088e11389ad00a205d2108c241044507360e6821110b5225e55388970dd2129a5acc51b09a11f563ea8aac96ab1bdc2d1859d05c60c9c16b462d99b22a8466286510c592d4e244840096a3028c4df4b4f8c5638b25a6c3510b192d2672b824e926f0b8c49b843a915b247420545038c1222b216ccaa907ce006400d8502808b08d402282d8808f011c11a47a195520b5c13c82e30f4122660b5889904752d1e33f8afa94af089c21082db935a295a16ccaab008e0b6c16c48a99a3e263c69d88a89683190431f81ac85272a943d28292967f14c4483859e9647246441c881b10b10b66023804505b1047e08f8b6a8a7f147448e830486a30d241c88ce30cca34841a8853f15492a2e18b8096900b0dd440245b59a5a16d20c6c18d15421942515c39313cd28a64c5819715bd284e40d892510b125164828a28926b0f9c49a47d58a3a0ccc403471f8fa60f9c1eb40e784d6039a236c57b08d9039e0738ab088f30c9c57243ab8dd22a9c23c84611515039e073835b0822120c09483d707be2aa211fc23f075511b63de846c85ff21cc23d40e795622a94529861d0f2e14c40a986f301ce2a942b18135155a2cfc1cc84d91002222459140e7928a0dac1b683a70e3e2a943cb853102a6039c17f8aa914260c643ea42ff940a0bfa4a2caa50f2e14c40a98ab1090618743388a0516462aa43fb84d3128a2bf217fc56314a618744b38a2b0fee0bfc26c8afc8e3f19bc502871e8fab0e0c30e8a0510e61f5259fcab109062ab4166887716862aa24e9c7fb13a52cf65028a2a967312b43994b3794b223a21edc3db05521822599c31b076e025a509c4830fca284a215c90108552cbe3f2830096571e5c30e8660945718644d485568f671ecc2d3407b80f62ab23eac7d508f50fee55683af07f608ea509c26b0ee60ee20d4c51d0611021655286170cc206a4042447b8efe25b447a847a8a2724fc2898280939f28ac4b642ff8f3a0bfa3bac3ef0ee917662ef8b510bb1039e5098ab081b7036c07389ce942709ac5094b23940a294c30e896694272a9411c8a1306b6294c50c4b158a3a0d32509c483162916062c08a12962b2c8c2088aa9162a04a41eb4a6b8de229aa594c6410c3d0f461cc83d0964708e45028aa50c3a294c4b34b1b8dba169a573ca7b15cd1ff652987fc961b18644d4896a919315141d7881314c22322582ca7b07de23fa577c33106052b4e241806706da2b4a26bc4d7045112862a084a095cf20e43ba46399346269431c42d589f6014c2eb42d185aa0b442004add954e118c07b81ac93332a9c231899889a70f9c2694adb8baa199432846318f7a0b82306c6310c191dce028877295a71f941dc48f39a2a347c4798aa495a3294c30a85310f321c724e5c9cb15492b3e6a4834a959b267c5ae899a9597034430d83808f171e2c3c789f090cf0d2443344a7894e2a9a562c8e90bb92ad67088730955f17fc3218aa490cf175433246478c8e2a82045c86701152a7619980ad0c052a6e18d8ae489c7033c2714a97875e1b542d343718f7619ec547434586e20d12547c79916f92a2e0cd8438834b06945524091833a0242540c51b09a129e6492870494cb206c4928972900b17ec402833e8e17034438543879caa0e1a3cac98b09691cf63ca859e812f025c39e46b38f821aca129ca5904a501ae0cf806a834b14c43cc81a4948b091c28449cb8a621e6450b48f38be614fa366c7f713950e0e554826107050e0637488490e4d0d3e1a78380834f069c3f546cb971e247457b870b100e1dfa1f8c3f111e50e8636586cd15790e6e1d0839b087128f659584009477095c39e4135954a1bc43cc8134946309c42e54a279c22271a512ce3f0c51) (ReplayFast.packedGroup 6 0x1ef445f41579562118c163415592922ac2096caa904ae0c4c15e822b0ede2a14143858a804b009455240918a5a024207fc257155101e61528ba680eb2b045ad827880bb27fc57d40599172267a012c0250f1201643c2805d15fa20dc4f8406992de2d5c4b5405d80b200943c28789107a27c202ccab106da0dac4c540578c3a1a6a02acd151009012e340812c804b009453d88e4804b02c405780250a122ac2012c02511c9011e3f38aa8808b08c42c5402794b61f144ce4025815e02c403c81d703aa072c5398a7715621d44013802506ae012c55582bf008a204c4cf8a6314b229fc4748b3512da1edc55481d30a460154353404586ae145c30d896d14fe298c40d899e804b009c31280af01622ac43a88a7714e61e043c680ad01461e6403c857d004a0f3c32986f7121603ec02381bd1112223c1148a3f137a25f44c084c0804b009c31280af01622ac43a887810f1a02b401281d9039e15f455582bf008a0c4c55440458612011428e8067100e177438285db13160a8c2a080ff0492015c1148a631032267c3bf870a808b2aac15f80af01621d4405680a3004a1e640ec81d5039e15f4184851d100e177438285db0546150455380ff008a06b40da843305ae2d5417181010efe0a544b888131311015636c81568097294c47a8aeb0aad011e52988f50a6225bc40f849d0a3204043bf8761012101163208055147e1d62013c0af01622ac43a88a7714e61e0405680a3004a1e640ec81d703aa073c2be81cb158228145508aa9004e27fc1ab88e915ee292452c899f102605ec28b402780d22aac15f8313061214742ee87050546009c2a5817102f20b7403a82e305ae10cc0d681b100b2011a013caab057e075c0ea81cf039608ac118898b0096015402b802702aa06d4219805d008901a655480a303ae15f40e585bd0dee019c52683f8804b009403481d5039e15f41e980af015a262c0fc878115621d4410c8aa883f30f4c0fc8369156107e61328aa9124a1f7c40d83c313e21894277877d140629e44038aa70efe16c40fc899e843329dc539826504ae249440d8a79078621344038625154e13bc10c877f133e07e64b88a59158901e603c8ab106c20d8c4c5418f80d20094113410d964e189c50740e18cf627c203ccaa900f209940ec81d703aa15f405780ad05ee095c1308961168a100421c82491556146c5528a63031e2ab447380e10f121ba4553810d15422a7a070c0e10d221d8c594407980f22aac0ec81d5168906a6554832500761d3a0c6c3df08220f5a0b8c281064e05c20bccad10be105c6554827d166218242ce415187be00fc1eb40918bca23443514079954a07640c6817903aa2ab4558818f035202c40eb879901220edc5408aff00f21bc421d8171121d01e60bc81d903aa02c455881d7031a06a45568091076e262c00083cf01461e640a8818f0afa08a44f18aa907e616cc1168503050e0c24549807909b210b2048c249012211cc5c286410e520f4425941a982f202b405881d9031a2ac405181d703aa15f4531874b031e10e437a8aad154a0b341db89330a361e640488b850c821f0433d870b16da296c52c86bb1552266c5c183f3043a22cc1da86971216243411c81f9157905e65538aad14c2028c55287990a622ac40c681d9154e2ab419f851b142e148c2a283cf02a21ba405881d703aa15f40e5861f0c8205c45c2898b076e00041148aa907e616cc0bc881d13b62a8c19381a8867f07640ea833f154e1ba405881d903ae075430f8641170a0edc200433f94c61bd2133c0df01a603945568a6107f506365508267140905462be8a7b10ee0542002c8931a2a17dc1a4882711e62a942fd833f0172283c002818c84cf028c550879d0afa099c0ec8ab103aa2aa43388435016202b4552842b04922a843ce8aa50ce210d45a2844b0a361c1c1fa8aac88972a9455086710f3a100437a8aad059a298c49283cf081a13840428617102a1e243bc82e7098212bc004844a885710ac28d844f0e0e1c3c1fa8aac8e1f29ac55243f5879e138443c83af0e1e08e43f98b8b16f61e041fa4707954a2a8430b870705cd112e20d8b1a885702c40ea81d915620edc20042678a622a920c7c531154905e626c8b31029d0546483891d107223fa044c6f307dd01fe31b842a80f32aa455881d503b210042278aab154a14c43cc8a930afa276c225851b15fe022455081d703962cc45b7814f02a2148c4e5843b154e1de43c284611316000457e826701de01e403f8abb02f2063c35b429990860a622d8c81b14b6267a0c1c835123221620bdc17b030512466778ced1a7e350405c876b0921060e0c185b0800702e40014ba7846209fa5d2c9250c61099e29885028243048413388c69747298c57f474b857e1d2a001c643141e2a9c0018b2704692e7e27686c50d6d2bd60cd819915e90b6e5588a6314c21bd40cc8aa6813f027c01982da915b2ab42a28a6111592bbe577884113f52bbe1a38afa9533095c577466d8606147403d411b82362a62047caa10cce1b0c336406380c602340478aba973b2a8430e8a050f6e0d1c4e7440f83422e12137ca63058d00c6137803087ff0ffc2078aba97332a942958986972f0db41db420b844e082c5c24b9382ee038c0ac4b91857e120c5ac47b78c3a28143db4b8d840a1f1c0d94b7f943a0d0a5b2c9ad0969))))) (q (q (q (ReplayFast.packedGroup 6 0xc9403887a28fbf2bc400e86428c5b3794316459b88f2166a3edc5af10991f4e1d7823b024a0e8c46b47d18e0e0ee23bcc60f0ef1040e37c8aaa8203040c08047c581760f423dac90b101d18b630f862c8f5f34b469a8aa7159e0d2c00e85e19a2a1782080c1010b450b7e5558237089e0b7a3d1caab046e113c16b47939246244c44b478d84ee35523c0cb5d1551173e2ea85ff1bba2aa41e58b4706a5032606380c90b9d057e160815f04751df615f8313147502e61e58b270172153a3bccd350c85182e6f2860a8397072c552418d86b60632004ca5b00111dbe2438716801f003c3b480d68edb17fc00e833a8ed70c9c18985008bfb379c2fe4765840a1ef40ed475984c20c6c2418b2e80f301e4554474f923a15ec3de8ab28e97039c1368aa08e7f29d454847318a3628f20f2c1e516020782397c261153516c61f385b08a9f153c554472d955209840d44729955208d41c9803687bf0d241ef8cc6806f0c6c01b462d944e18b45b08df88e43027c113450b908627ca152caa9054a142a219c48506b60f5a1a4c3490cca26e455c84328cf32ab42a286788e2f02b410381da8c8734545528af10b1a190c69685e08e0f095c3838aac8e27146c21f470f8cce1692383c26514c91c165318463133d1bb627384068db31174230893e810b02140b5827584761dfc13a4037806e1f322e8cc5512b61742366c5e112761752359c41113f10ea6556853b07511a8e5558a530d2d1a6e46783a1152d13860ce84e08b9f26dc3ce85ce8d2b2cac55046918c12263a33ccaad124a2a8a045c08b109119d6552853114a60a4a138c2710cca26e455c8a308cbb2a84662865110cd125e390849685f717dc3048723131e0bea027c10d009d18b670989c68c4f384c4e646219c261cc222bca1b08ad187e50d8dfe8c3726c422b460b936237fa1a5cd4b069516366a5858c853b0a74691400b853a002a04cc0991a45182604c8d248bef026400545f3912617ca2eac8930bed144e4498d2086930d242ea439186920e42138c2710ba90bce2898aa8836f06dc55642e185c208a20d8c6e90361015617980548bf71c5c38940cd8de203322b4c4870ad1063612c818c8be32c0c552452982fa19e227ec2f31009103e12b852883af075c55641cf839e2ab212dc363081d027e12d809e873f031c1cf442390f613f21fbc42315610c8e19183f682f32ab448e8178804f29dc01345ed818e278a1edc3db1551178e43c86cc81b7048c06d45b58dda1db2296c0d10a59125e3918496894307b425042fb8df60bea24bc49705f5143633d87d0821b09c41c8401d81720074373810c8a1708cc30444c3854617b438c446586060ba455644198cea1f0420c437586ea11920b3c10702cd119e564864f0475119655785b487d7121c5a843d987d61822194c4df0451082e3e9820a853f119c14f42d18f46001a137caad10f2130a0c0c239070500f601e803b0cb905a62858ab0823313cc3e0880881bb1ba43c9826e809301241308aa880932a9452980dd0a46046455483e70b620ca412481190a4603745528a5315520f9c2d880490906275c01f80bb140627fc4ea89d905a20e7411c88d9004a206c1e7892502fa0f442868027030213d4208886515c6289408a8465152612540b4823a8653259c11c803e82d305a42aa4107820e216215ec3d90c95004e009800d057a0ca22eec64b104a2d8431045298636025a02dc2e30a52016c57640cd8cea03322edc59d0202177a2e5c227006a295a2dec9a30d4d16ce2668aac8b63098424183d68b43147448f8af889d71354275459d91d6168202cc8bb00b115e603585088adb1eb43cb81e0858f298c1634569866602b415f830a8a970d3c24683448a5b039456b42e795422814173450b86ca055a281c83913f5138655384630a1512ce55584b3007d10ae27c842a896708e428044af8cfa210c2bc44a1823a12da1efccd90ca20f7a24bc8a90df511ae4d68ade88b30c9c41f4423887e2cb421141fb83f607a209fc13f0bed0abe31682ae87ef07bc23a83f715a9115e396872f16c237f2225c81b161510ce1a485ca885724942f1441d8f3214c45298aca880302ac4fb43f98ada15a452a43f187e216321fac87714410f7e671866484bf097c34a43d3833218ba0b2c16502da124a1a0c517092d0cfe0fb820315750bde5558877097d06be30d81af0eca1d7c4c6896c85c3202c3fa8b12826704cc0ba42dd8f721f3c55e4285956206640ab42818f8e0b8213ec45908ad09de0128aac84df1ebc3c842318f6a2e6411d41d9819e076210ec22b0fb50866132825912e50766068896283ab2374070c77f1599022653d80e111ca11dc044407596b62b0403a8aa882f72814439402582f600940ec81d5015a08740568ad9154e05ec01281d903aa055c10c421d84622b0c53186f515620b1c10e843884631f045bd421d8a360b3454442198f822a9c55585830e7e2a245bd41f995820f9c57d4107820e218a0ebc545123a10720e7c91d0509072e3cc8b98836b08ec424853d0ea506c6292829b151d05ee0bd8aa7004a07640ea857d0c1602b45d287bd0a8a13d40d88aa704de229c3748aa483632aac05d8399145a0d04114407584ee01d20d6c6350d6505ee5c78ab108c600940ec81d5039e02c4056815515b203d4492846b035905e644284a082e3) (q (ReplayFast.packedGroup 6 0x1e5c003836b06da1f944928a5303620fa45048a0b0066206c3788182806701ac01982cb033e01cc34782a30bb206dc2eb40339552206c284823d006608a413d885b0c1a021204ec2ff00d61bc40c14093872e21f41d48380810b21d40b04079956201e45558317009200c40d88aad09f20dac1b682bf052a1f9429f808504da14243b4828305461522042c031155a01241b5836d0fca2aac18b82bf0a7e13e40428079154218740d88aa90ee614243b4807105060a8c2ec8a0505a6269c4d48516810b01241ad8ab080f3012403c81cd000d01e65588aad15560afc554804906da0dac591875880932ab4554831b04c201245298b4d124a01e4089818100760f9c16a827b000e17b440d87c51426216c30a84df13ae0ac44b381ed172501e65548049169a2ab403c86f10bda1f1203cc0491542281430e879714a619c4042406b8a5e14ec393816d0bb101265548261063606c45568aab00920e0c01d82d509a61cb411c822b0f02001c5588b231036249415f8b9111b2220442d8b2f013a0284158819d01ad012655884f915522a8430e81b115562e4402482bf04c228143cb831b12ce08e403584110cf60f6c4b2803d0d2a0b3c49c807907c60a9c268844903fa024c37886f307560bcc0c283c90702092c11a80ed02ea0d4414688b681272aac55481b117222a8430e804902d501ae5558aa903622e445508a050c3a01244b3879700d606f404986f305d1024e0d88aab17222aa4550861d009205aa035caad1425012655582bf0636069c49b87a280632ac41138093030200c452981b1155a2aa41c1831b04c200ec1f382d5043a09ec003881b00d6249442d83dd10b221d4024835b15a6236443b88ef0fe10126024883909e9024e5588aa90126089c55080e7155a13e440d838d076e09241d686f3124a0ecc42c43ad9542281411380e7155a206c27c861d0f2e294c492885913de02121c6caa915422b9c39742e995fa03ec59242279562089c3ec81b085ab1024558422795622aac5508aa915ce2e220d8c1b109062ac210ec74b169a0db43ba41b1954e01f45538aad15560874135846d0f7a0ba45538aad1556087423687bd0a8a09ac1d683c315621d3c48e857b05aa10740d88aa1108214d411342e9800e2ac41c682e888db09ac5458ab0843b2aac5538aad156213e4492846d04622e942be821d155111b65548aad15562ac415f84f916461cba20ec7970ce211b40518ab6875b2a9c20e83ad1551107603e8aaa85d30c5c15f8881061215f417443c396a22ac21d6ca7b156209840518ab684132a9c07b8208871b247411841118b020442169c41d12d901ae55480930af201ac024c19d00910a7636f85ce846315ec318413d827a19a2113c6e915620afc24387990a4a2df416981b10d06000419a82e10e6208c210ec313057e170c29f83c2808b2aa41898044839b0d94558412190b607341c6404d809a0482042c8730109002e00587231a2a0a72007c36d001d01ae0358325075a087411346ab94a623d43bf87be81b31fec2aa40d7844e142406c80d68c8708e450c45b786c6295a193cae50b6e0c9c517454f84ba00ec1f9822d059d02062438080857b379c6fc82bc8a5b190c02a40239a8214b469f4021804600842a746a5819e03443ae401b81be03943ae40198032006c2a746438dce00122decddd0c59141653d879b1406251227ac31b0e0e1412262c9ff0b79128e1d781868223288c08841a9955200ec192823703522c5c5b3440988120d94251444588ba11120b5caa10f2e18740b583808947044c2d843978e0e2cba1c0caa10ce2281430e87b7139d0c1e3b386170aa502061aa80808557131432142778bba38ca0d3c19b1689001e5588007034e2aac1e78aac800f121c00341d99a5a1de20c3caad069a04942c740078ac6001a086c9230011001e0038aac81df206c4cf81870655012602480d6800f001c0d38aab0bda16ac3e240078d62069c55580071552212c42a80ef100e076427a87c509be1262077c02504ae0ccc58880ee806f2aa412b82ab006d040e62a827112b62c3c08686910bc205fc5508cc50a261eba077caab14a61e64298830702020ccc12b80250a2a0c743b589db02061fdc0778328834f2ac413b80071552121c0d34277955a2ac43cc83810de600945538aa9000e0afc3778199090e09dc2e1860304ca147440d81070c4a128a1c0cab1090e0e5c5548007034f09dc15f8799155a206c01289250dde2b8408381a716120384312894f12960e02251c2bf0d5e128a1cbcab1090e2ab415f8aa9000e0e5c01286ee872f2ab41cb86f10766116e3c2878913e10e5e553845b10360afc5548313000e1e640cc8925004a0e5c2ad81070c4a1abc251c7eb121e2bdc389894f1131116e554800704ef095c24382770b85001e35584f514f61e6435885710f221bc4379883515fa2ab448c8a1511fe242417086af0d4a13c45c7845b0946001c11d42d18db617a43af82d08af3024c2bc404782d6011a1abc1ff004a079a003c357000e1f8a307c71312d9011e3bf80468bc3183c2f040078ec2001a169c6f10d022a3a112c22505a5020615f844f01011f9e3258626870314ac1c0441d80d2146c5b542958fca26fa0e5cab1089e238a045c41d0a621e640e58295011612622cdca9b0b3517866968d350bc20d2a390c7211556) (ReplayFast.packedGroup 6 0x36243800c806320e44f8400d806201fc0cc81ff1422043c550812b039a011c5568aa9049621dc18c8227001a028c1db856d023e00dc42085e2806f00dc1138aa90636095c01880a3001a01fc0ff81cd076e0c2c1968331033228440878aa10ada1fe40958047155a092c43b8319167a185c033806d135a0304519822d050e0e241ec4037808e2aa403f80310332092c0ff8a11021e2a84051856d02562ab443b891d006e22c42a080f9018e240c5024037844e2aa401880a3001a01fc0ff81cd076e0664508810f154215b40958047155a092c43b8319123a2a8c40e80c1048e01b401b861300ce22c44398a04806f011c5568031155201fc125891d1546207443b84b1044e095c051810f154204ac0cc8041001a0fbc0fe88b1049a2cf401b8095141a0a9411a806d0f0626b208fcaa114c62e8c21f851b0c3a281417f40f987de07f2033caa904ae0c6c1268b3d07261ca43e68067054903060878aa10256294c4d6878308f618740bd40959542185c4fa866114e229d436e81b080ff011c03e8aa680eb3b2c2df4047808e1f645568828808f121c5508031008e066402081ff044e2aac1f58a11023d011e243804680b72ab444188ac808f028c5548aa1154e10545568a610a8a01d4113803115560fac30e8a0500fe281430e8227001a2a9c20a8aad14c2151403a8aab07d6066c0d081a3066a03042108395000208ac02d83ef068e07f439284db02f21acc28483d7030a090c2018b190f5a16cc023851b13bd01fe2ae807f0f5a04a409584db128221cc42083ef142a24541e2852103ae272203ac2271556122407c8aa90352028c1928031044e003455681ed07a62a9c5308545021e02541f5891d0686100c19e819b0d7a0004115863d122a01d44808185955a2a9c53085450f521b943bf881300d2083458c40f9814603e20bccaab045e10840c2805b068d03e6550822700622aac1f58b7301f20664020870e81f3089c07c800d155103e65508aa7082a2ab45308545044e00c455583eb16e6122455480f9044e04a40958aab15420fac5028afa81f3069c03f819b0342068c19a80c1072a1084000822b00b60d1c0fe80f90f5a077c20186d30dca1c543db405b955a08740bc805b086e090a07ccaa90342068c2108aab066a08ac1ca8aa1140a18741f5887311ee2ab42a281cf0962090c2d9843713bd01fe5028aa7082a2ab42a2891d006215745088765040e01fc4428883142a0d1c07c81f2830b0954555822b00020c94556854505be06141b082e3048608741188b1880ff2ab45538545123a01fa0d3caab089e2a9c20a8aad14c2151411383eb16e60c9411b81a700020b141b0825505be2d4c121819b02f22c6406083470461069e555844f155a2a9c2a28489044e00c41f5891d066a069c508876506c6081c5a982c300fd08c60fe84cc80ff22b448a8aad154e298403f86bc844f2aa4018822700fa2a9c0ff819904b6089c018807d021e2a9c12581ff03320104550823084b7121c508424b83fe121c0518707096a073409383b8846320e454f811f09122842113c22710722ab453242279556121c05188810e0d0876442857483fb245426b408f822a023a0e6c123034228420dbc9050f4e28e20d8caa10b4e1e7c20d8660827b045409e41a7801a2aac1ca8720833b03741a2418595560c943d1404f84e224ec0274181821a3b2c0c0834e83070efc75941818b2a03720becddd0c3505d61bf874282db0dfc75e416b93ca1d0a0b0ce491cb5044e7238738822317dc391410d9dfa1d1a076cefd0971037677e82b2808f011c55240d78b8a0c9a066c56f0a150286465869a813f0c1c552409d8f82033204bc4e1154d022e03585f280f3045c12d400d801a027a039c48f11f101ae1a4851280cf2b0401e40339322264c260403180622ac4019806700d601e448385710a0a2ab443b8a7b0a621e64374804b0186044404b8b0501ba01cc48d8911101d01e63ec8aa680d700cc55887d9155200c40338aa7014601ac12b807880d72a9c55680c300961ba405d83b30c4a08a40358a03073e29dc045406780662ab45588067013a025c3ec8aa6813b019c1328ab115560afc4974097809614941f7406780662ac455587d91562121c033404f809e1992049c67b13f10216115807480f30c6c0258ab1090e1ef455684f90cda119440c817c80d7189450180730bc62a9c53086e913e20a6c2da85430ef60304086882b112e1e4c3ed406781462ab40188ab109f22a9c37485450f7a129c03582bf062e26fc29f8067046101ce4ff862480d7009c49286251406143a033cab1057e0c5c07f8096809312b439a4033954200c450287970c3a19c44398871155a181c24785a501f620dc57e80331562028c57040339556294c01984df04ea14bc38e4033954219c42d2887101f61f12018c03109062ac2018c079009200cc01880e715421d2c0d8838300ce1d22019c35b156100c65588aad00f2294c024836b06da0d94003803103022364019804906ca2ab40038b22806700cc1308aa88067206c4928aa9063600ec1f3839704f621f442d83a9010900c6556804910360dac1b6892500f2294c550879715520c6c0498aa10c3a1e5c556804906ca206c0038031124a01e41e78a5306be19bc04e8aad006201e41e7804906ca0d7c337857b10ee2aa4130831b0c3a))) (q (ReplayFast.packedGroup 6 0x24940cc8aab10d60234554807d09f202ec07583e1056e175c0ff870b06ce150414b8550811b2aac03e84f9124a00bc2eb808d0197032c1e6416589f20f7c40681ff051105560b2823b11ae111a00fcdf11552310405c801f0795045e550866715561e9430e837513860a74173853b0bca0244486890b0b1206e4363844107ba124a07ac5ff1a2a0d1a04bc7c115fa1ec2046c2a3064d021e3d6862e80872ce411885f9112a29a441d8745021a0d3c06e8533006d00be5538463040a1f041ef80af01621d4421e83bd02aa03d40ca8117012e2e340218997005e02340f7827d010d0d9e555823b075e2a243fd8b4b10fa160c2aa836906ce262c22c43e1840a1f0407543df840a1f044064327954e06640ff8adc856f035419341439556294c55087a501be2a2443e87ed10f621e45ce41418722013c304898f1a5a0adc1a185e109222b3a075c487154e066412b8463101a02bc058875102aa0ef407a811701d626cc1768043132e0e4c0a1814104f50f764948abc85f3121c17c80b1015e1d4421c4375954228143338ac683532c1c45e87e7022606a42fc8e2d0e8218ac1ba43458f4a10d2167c257154e2034057898b143a03d44d980eb132e010c0a18141145506a62e38345059e06a21ebcaa1140a0f721e4cddd062d05ae3f385c7068a0b3c0b543c39cc224c43e142d387ae16f41a285f90e8204341a780dd006e20ec53482cf1bba09da127c7e705a60b3c534883b006e0ee472185f90e820f0c1a783c91d8e093c42b437f949e0dfa1eecaa10d86186411d43db909208ec3198752868b38fc1dc42bb9556035406f87d502c6056a0d4c5f90351047e3a0811e83531d0415d416b8bf229a40b5419d912a043453481a9068905ae41d816b01da00dc0ce4375912a0aee0868a69069e06a641d803701b90586721816114d220ec0d4810d069e03744d5803681cb13f41ba8de70575025606980e5012904ae2098203025503b676580ec806f3b2c01b43d99d523ada1ebcde70c3d0f26769849a821b3b4c08643c39da617d2089cab502250ee63108112876312b408943ab8c421cca035c06b0c450c5e2ee862685a7192c71a42558dd20c5a096c5e704a9005e1698ab08023004400b812c86ff29c41d5435d890a0dfa158c35d154905c65308170852b0a54558413f856204fa125c4870495069e57481a6808f011c5584195832a193207cca0701f10eb62a78aa8801f005c007417d86fa05f20d1c6fb092e05f20d0c1a1034625840fe43ab9212280c32d439f90ee2c421c0caab14a61b5a14cc4d509d20a620adc15b15550dfe1b2837e83872aac529887f038506965528531121a1ed2033cd151882331c1a48d1f1542019c55240e99556030c55287990dd214c430881a50176294c4c38a8901d226dc1d9838104510e5e08e85b087131e6455585310dc610ec2f884790bf50a765508aab140a294c1c441b19be20a7205ccdf1067602e40d8425d84ba098c514429d853a06c202bc7a500ad0e26555853106220a2c1da430f91420c9c4fe425b84ae0c3c12d421184ae0e22032c64d07e6095c08780510c5e2b7c5148149042201945cd4013815e004a1c6ca950d2d0d8655087a506c10e263f08045037d02a628b80a887071364400404f809e05e21c0c4eb04750dfe12c893481531374288404d8152013200fc01f0ee1015e36284dd00ad0d0626e834086c319cc520435f8336054a0d2ca5303490d76295898486a72c9c578433d8a720cf21a3cc4118aa256c2ea40558c562252002c00511560152033cc4100cd08c61c883490c1201ac31186fb0c5a289c1188ada80cf256c03342ff9a5a31041a48c55161e01ac17f434380d634d2127c9bb169e093a19ec52b0bca21120b8c6e90eae18dc0b843079556169c18342ab8bfe124419d4067855619442488cc700cd0c9e06780df04390c5e530863f0f7606d218ac11d07c200fc219430788a21a4a17fcd3507e10bae2418abb07ca0baa17ec44908ba0fda0f4c33f03d22aea175c31503de2b52174c44908890b562b3856311190b4e3a88156849f1c0412742cf905e0582162ca7f10261c12161ca5b15790af6052888685670b2416589ad0edd059e28e833302cd0a7e28b89b5053d0ac66208c5504861b32152c98b08d508b62b1879d08690546116835d02a10a7e38185168537179c386429589060d6c268428d954e03dc0ff8463008508fe058898b076e084211ac3b1047e08d2028c10f04ae014405888c6850f1c5c58e8b9484e30264088426d8a76124a12dc32d0605095604a8516849702b43be413f988204fa0efcc4118aa077a121cc410ba1056e0ad823a8463008400d8598827f31544ad813e804737c437d8b070b7a289c578802312e908be52f8586844f0af4719421d847615dc29d8567146e11a2106c4f906b210320f9c5630f8207ca0fec487132907ce29d85e50855077e4ad835282db3aa40b641cf8276168a0e6ca0508a506de502866713f102de05b847e836337741a941a989ca05aa0d3c0af01621e1a0c2c2610b8506064dd8b4905d6174c314417b8c7e13e43e3842e82f30e441ef400d801a2ac2095c33109020a7a08fc83b1da6060207cca71036d030630e8a0504e9025648e88771191022e5028b3280ff1f2c490873e80cf022c578404788ea113421f404185fa08ea01bced30b29) (q (ReplayFast.packedGroup 6 0xe8c0d982a3013e0cba07ac89514d201e206ac649150d021e07a80d5010d04466f88226821b2aa44838a93090e1452014c029156103e627c86eb16821ae207ace2b155626ec2718086812334b46638d5501e9021e6f8818081072044090407d85822302035c8cf119601961d081af13c100a60148829155900de0a3860107661ab414b4029890e2aac01b8d5518820e442988aad0f4a01ac032865d0aca15842af866700523acc0cc807d10fa21e41cc8a350c76184c696869115ee020c37d808717460caa043caab1bba31041c88609022211bc30d8e610c5638ac75089a7141e34544198af10c5a01242fc807914d238fc44a407d955614c455680370f4a01ac0328667037101962b285670ac2157c333819907be203403281ff0c9e2e7c1d7807d032a021a03ec3df0cce20340ff8b9f0c9e0ebc03e85850d1209bc2168a5b14b2242c4868470810f17040b2406b806e1e943338aab155a00a40cc853101222aac01b8667155a0664554886b00b201ac4838877010e047c0ff810c80d72aa45558aad006e21ac02c83f3005201aa048c14302b6241c43b80f9167e02442f585e9062207145008861060d056e55581430cce056c0e8811f05662e8c07741d1955602b41a2866715520ebc0488a930a2a17b4532881b09f224942ad8a5f059a0acc2c385cd0d3d056e0ad87a5083d056e55583450f4a045c43e8ba302b6204c25e83bb073107165008a0714b6296416e82d110dd056e28b823b0dee14ec26c8493073222d425e41179556294c544811681232aac1a28531145e2afc0ad887d174602420adc5170bd217ac55583af0f4a14c41fd83b510421a8452d8a5914a2083c474886f16c5050e1a28b3d00b2294c5c383af015a286423d82650a762afc4448b1502c5043608682f11019047e1ac8b3b0c9d02462988a2f0706145c1cc863b03a1021e5558345075e1e942988801145e2afc1da86a10d121a342f585e90a2e20841fd8a511496083c35382c280d72aac1a287a50a622aa45298b87140a18745c7826504ea0ebc29d85e5098e124c568851d071a21f457c4059868a2cf45298a050c3a1edc23d85570a2e14ec55f80910882268c249890b121a1d841ee4037955a2a8401b81990ace20341ef81ff0ac2157c55580da806f2aac5568aa110d600a40cc8037120e21dc48e805880cf2aac43b819910d6241c48e80599556294c5c78a8902b6077428b85410bb500de7158029155a2aac550886b1c7e18ac6638c4107220d24304895b18aa01ac0888d550df60df401b8ddd0c362ce4486890b1cc23acc0cc808710fa019c316889514d20dbc03c8ba3171e2b0c02c408780522ab45558aa110d600dc486890b03322e3c5298a8900b101e675084e5023d019e6638c41161e31546aa806680b3145c0b040379556294c0cc8aad155601e443e80291542331c4358e611c7e2dd401b8ba315fe14c42aa8b8f038a2a84435851712ae016438288b5092500de62a8aab0c563acc2988e2b1aaa2aa475084e514a62e3c6ee81430aaa19143fd8087006e08ea03cc029155a2e3c550819900522ab4663886b1cc238fc1068aab10d606642988a530a0e2a240ad88cb03ba145c385807710621f3c3d588af00f1083662a8eb3155614c45548a53171e050c4528645010d01e655487b907be127405780b115ee267c5198641103a01e41db880283bb2aac2988517076a167c2ce84ed0e161eb426a810b040a0f7c31781e3015e19fc50e86b90002133a0b0c81b09f224944e285df040a1f3c3dc849d12e1050e5c78aab0bda206c27c892510b60adc476897b114a18ec1cc410d87e60664317810f08e605243ca825d0ae5021e7508aab0a62355403b8087028500de6208391069218244ad8c5500d6044437d837d0c362ce42fc8741021a0d3c06e8037107629a444a862d05fe1f1c24f40438c16010a0a1ccd918820e441a4860912b601ac08886fb06fa38ac45585e709da2b6c2ce8ddd08ae18b408583b10bf205842e385fd067634b431f87c70d6900ce0ee867f00f900a60cc8aab0a622aa42318aad0052157c2b085670aca294c0a187a50066083443e8b7510f20e643f68603173a184c28e853b140a155c4c1897f0d390836555853103322ab40148a5302861e9401986670373270c2c4829c8067199c2b285670ac2157c55483df101a01940ff8257173e193c1d78195006609cc217851d02c9065643e839908b218ec21686890d7505962dd834c8287066455680290abe15842b38aa1101a07fc1ef8aab01b713e405d858480fb0f7c40681ff0d6d0196492816480532aac5568463033214c455481b90f4a0d14032807d04ae08c41aa87ed0dea0e8c2c182cb0592083407b841716ca0a944d682ed0ec6036c291837906ee285c014828d046901f655583450f4a199c23181990a62206c03e84f9124a216c0a183550746160c1d488d70d8608ec375819506b1050e492881b15560d143338a5302860f5c50c8abf11120ea2106caab0cce14c455584f9041a0d641728991076a299c35c890b121a1b1c1124195813e2662032caab068a199c23181990a622aa4435808d04ae08c41aa87ed00ca0fcc0ca83a30b06172411f814907be0e3432783ae84632aac1a281990a622cf45298a050c3a0ebc1b38a190aae14ec55f8889130625fc26441b995562ab4550853114a6) (ReplayFast.packedGroup 6 0x1a1415684c4803318743d2896d0fba1dfc26e859c802f0d140a14009955200a40058003156200445508aa707a607fc0cc880d002e1594556800310721eb41bf8aa1154e2ac40cc886b001229d447887e9008900260058aa1155a000c5588aa710d6246441c837f033227c45c7844b008616bc5c7844b0d5200240194017954e06640ff841708c603dc14688d302ae00ac1b48017031e088c01a8177027228aa008caad1146000e5588aa70052000c554831304ae039455480290006092c2438257057e0c4c06580b3150a147400887a5154e06645568a050c3a00642438aa90052000c12b82bf06262a9c542801100160f4c0a4814b051e09ea00cc81b002626a44d380190476010a00cc4ef027a21cc4f4886480271c14307400381962aa401482bf0626121c5538199155a206c492800301022e8c077899f034e01cc4318107042608ec29d801a800700440658ddd002600a415f8aa90626121c5568df10022032c0ad8aa70332398400581ff1a5a3554620839106462c844068d1518aa02bc04c895b009e005c348883303463acc37d8e3f000609945324013998a004c1328b86802738fc6f88d5518820e441a486910df62c1c17d861b09ca3a845548029057e0c4c243815b154e06647308aad1a5a07f4059801318aa2c3c00b895b06861f7c75988bd0352006435282af075617e403c8a69112a16f402c8e2c80372a8c34e88df05bd000e1e9814b0292043c1508a0509ca3a840cc8ddd1aaa03ac0378239143201a453f89a708ba118400182b515e206a2008caa900520afc189848702b62a9c0cc8ddd155a002c0ff8d5518820e445508cc702fe0c8c590880d0692040c58781d9015e0bec30d801b150a03d419683311d660584048801100a9006e553800b03fe121c0cc8aa1101a00a46ee81a71882331c1a48d55154e06642438aa116422c3c005817f03b237c445e81030c160e4417d861b03fe20340578aa900520afc189815b1cc22ab475084e5002e3acc71f81a900420064352801b00060abc04883ab062e02e202ace3f1bba182c2fe83170772398475084e50bf20b4c03c8e2d00aa29a2065c0cb036d03ae1e98149029609e2065c487155200a4075825700260afc189815b154e0664550832300223104554802901d6092c4ad8c55009e35546638b0f00162a840bf81d91bba2a9c15f8487150a0cb4198832302c202442fe81ff0626056c12b801301ea3acc1c886910df6182c17d861b1c7e19147308aad1d4213940654011846e1d34519801082c3095c10881bb07da231207ac487154e066423188d30ea20b3a075c1b7155200a415f8313090e056c55381991bba002c0ff8aa1101a02bc0e58e3f1be235546208cc7069234b4553800b154234544198199090e2c841a3858d117a040c58383910c121a440d181ff101a02bc5548029057e0c4c0ad8e61155a3a8427280171d66032c00c86a503820abc04883ab079202e62fc80f4803b02e400e81b0801703ac005808a826f2aa447882bf04ae1e82089c35502ad03ae0148aa906262ab40058aa701d6044c072826504ae2992089c02915520c4c3338b87140a187402b82651562066415f81fd15f202cc28e811f00861dfc11d82c512d903ae00581b681cb2ac40cc82bf090e069c18040cb8fce044c0b585f91c5a1d04315819c80172a9c5588aa110d6002a022cb8f089616bc019c1610a2e1fbc4348b368017002c2b28aad123a010c0148aa115622a9c0cc82bf090e011447b80330102069c5d183df042a1c2c11d8b8e8067002c0228a7514e22dcc5548aad1146095c558802906262a842b2891d00862a9c0cc8033171e2aa422582ad0b5e162c0b082390bd2145c31c8069131a296456140459552002c55688a304ae2ac4014831315422a9c0cc892d006600c40228b8f0aca247402188a3155220e40188503089619dc5608a03055a16bc13d858b02c2250c27f8517038e249a022c677142900ce5548257090e0afc1898323154e066409580eb08c60be41cd83bd147a07dc185838b089224fc196833f09f20fb4218827b032604dc019400b8016121c558400b80522aa40058aad008a095c2b385c3156101162b38aa9062629941e084250ab5002e00584871561002e556802915422a9c0058045156200a4554831304ae004c0cc82bf089e291a008c25700260c4c2c580110db2287415040459562066443580cb034e0f7a005c00b1561010e2f2826c801700a455483130016145455688b70a3a35547308aa11c7e3154663895b05fe2a9c0cc82bf04ae004c0ad80170086124c29d8eb318820e440bc82fb0d221bec22b864509ca3a8466c8d2d1bba182c40d828f138a011410289710efe269c45580031a2a03940ef824e80872e3c7598c41072205e417d86910df6115c4ad8ea1198e2a8466c85e70bd617a42f285170cae2b0c52d8a59131a1aac6ee8e2d0085002e5588aad19b2002c620839102f21a446aa86fb02fa37c40148aa11c7e13947508aa9062639846638aa703320afc435892502b6032c4ad84f907be0bfc6ee82b7015e005c7598b8f0eba06a20adc26314dd04b62fe827681ab2aac59e86f8813f2ab448e88770a62241c2b28a2f068a04b404f80d48287294c23d41218386091204fcaa7033207fc24387a50a62298c5d182cd05920b2c5b282a50ace0d8c07889dd068a)))) (q (q (ReplayFast.packedGroup 6 0x11cc4d784010a3a041c42c800706aa0824540896103922e82030caa908e626bc32a8ba302ce180a02acaa9015626bc5198a810711014e20c88e68097030c1d9804a806b1f4c5554017954e07fc1328aa703322aac29880250f322aa440d8837006a2bf4086831d0a3a00dc00b84df0d02128c51f40378202216c08a81ce806b2aac298838115fa1e6403b85ab002d00c62b18aab0a621e645298381065201f200ccaab079e158c1328531090e00941d984df003221f45ba81c90ca6145c00dcaab14a6036200cc4df0492249440d8563154e07fc0cc8aab0a62121c01287991552006c16582c9075200c42b18aa9020208b42f38aa10b46172c00c4031875e08ec34f8187054619ac1938aa1000e2bdc2e58b1e8037249455581c900ee01f41d7851b024a10fa00cc11510b500260018aa9090e2ab401280090b86099415f8313107e2992004c003155a2aac004801910f20fe45548025090e2aac43e86030a3a1ba43dd801b155621e443e80c304ca07244ed80fb14a9006e00d8a9d0061006e530870b0086151403d881307b500660018aab001200643c78003155a030c01b401980061e645568aab0a62002400c801b006a298431f881b05ea2ab453088230efd00d603b810d0069006e55580190cf61e6449e8a770dd21eec298801b00a6030c5308487004a2aa440d8837107a0ecc51a824909be2a8412a83390801014e3cc867b155614c43dd86e9127a29dc00d8a610c7e0ae435d881b1046213c0d5401b8c7e040403b86bf0daa1b440d2401994c218fc37487bb0e1605c413381b480132ab40018aab090e009455480090f16015412b801b10fa0e7c5ca851d0f82014c030854709e60a8c45d83270031018643c867b07322bf431d8a3e80a701542438aa904ae2aac556801b10fa2e5400180090f1614c43cc802508b201dc1cf851d00861f04553867b00a6151c27981ad117606645558531090e294c1b3801880a721e433d839915fa18ec51f401b9552015412b800300121e2c5538199155614c45568487004a1e640318061047a01ac0ff806f021a2e54029807701920b2c16483b7154226b432c801b005101be0018aab018a031c3c58aad0a621e6408c85290bce16445298ba108b501ae031806100aa000c004878b155614c4556867b0f3201bc086865300ee01aa037c0c5018e000c3c58aab0a6219ec5568119004e1f0429485e70bd617a427981ad0b222b8c0af845104361892035c5ad0b7206b41974063955a002455585e280c3015400180090f162ab455585310f32018c030406588320f42031c0d101a601dc086868a8063206c33d8487004a2aa443e88790c06147442c84f715fa00c2030caab155a000c23b85e308b6005a02acaad0012299201ac81b00c1005e5558a530a621e641cc82291512108c4ac823a80132ab40018aab002e0022019caab0d56294c2544031873218ec51f40299556294c5c783b4802f099424380251552158c1e78011002e04345ca89db05960b244a18a5704920eca00bc67b0b521bc431d8a3e80230f3c02a4009954e000c55680270ac61f0401482cd006a29cc0088a6308c6085403180070a32202431a8008802300d40018a730f122ab40128487154e06640088029059a005c16482cb1552096c2b187c10e16009c1328aab0f32018c0ff89ad06ae00c400388090bd617a4032831d0a3a00cc22f40658a621e6455489db102e250c2db843c80632a9c5558531090e2aa40958a5300622e8428e831c80c7000c5558aad079e015620c83b2806b000c5568aab079e02741d940338b1e2bdc265829e80632a9c0ff819906aa0c9c4cc86f50546018c249834d04a2233c47440178006158c55687c10e16009c1328aab14a60aec54486ab0efe08ec4e88a030c6a005c035890b035e094c032402980062ab455381990022158c3e0870b15560f3c24380250f3211643f4801713a21aac3f68ba308c6008640d84bd076500665c78ac30a31005e0018aab155a0f3c2b189db01f6194c2f585310e7a1f0438580270cf61e6404e897913f208a41cc81bd0a021a8411087110e12114405083af042e18d432f401195560f3c2b184870b52206c49284f909be12ac31d885b0d162a84109808d15ed000e55680110006022c5548ab10052005c550824b0031006e20b86ff01e604ca00cc525063e051c31f8ab114c22c8c40d8487104613c427b8b13134e1dfc4a6895312aa2124295882d142e109c370400b8a8a24742928a6100fe159400587190086206431c89a0802f000c0088aad0a4a159448e805b001500465588011015a000c556802915520c4c0d082bf090e07f4125830504ca147440d8107002e206c24380ad14c2203431f8a7d0a7a26843bf401795422e1a008c003155a230a005c28109e62952004c29f15ed000e558848700062ab4558800b154e006429b8029033212d409381230062005c0898395174603bc57d8ac1001200442b2844f155208dc3d28313013e04da00ccaa700522ac40cc81a7002f2a9c0018ab10012281400580170a6e2bea00bc567002e000c0048a050a05005e0018a7516e6002450287a500222ac40148aa906260afc12b88f10fd2005c11c8b0d00d2269c1a0877e802f00243d287e9002e000c1bf8a0500222ac40058aa7155203ac00c851b14920b5c1718a2f085a23a44a186fd04fe) (q (ReplayFast.packedGroup 6 0x12145528aad066602b41cf801f155a2aac0568003090a2aa412c8333073e0d7408e810d0a6206644708337004215c403b801c80432ab45558003090a02b4554825906660e7c134810d16be0b2c1648b970e3e00fc3fe401f954e007c556885d154a149414b8121003a15ac14c401f955a2aac0568003090a2aa412c8333073e09a40868b5f05960b245cb871f007e1ff200ecaab0a6200a45564011954a2aac0028aad015a206c00184850a622aa44148af514ca17b4451892509f2086410089d713de00440ed83c703ca21ac09883b70f5a2a84145831101ae0ebc11740059562001200cc003090a2a940048199000612145528531026a03f44468173016202bc487896880131eb43cc83d2800b2aa40018261090a00140948aab154a2ab44148af505aa00240c68059003a2a8443e8018803b000c002812915521214004818d155a2aac5528a53151220a457a82d5022e134c1ae8051171e0dac1b68517145204d408c80308033134c028836b06da28a44c5802e801300145528aad15562994461800910fa21ec0018aad15ea20a424283bf003200844468a63016202bc4b44009955a000c0028485154a20a457a82d5124a010c46184f9155a249440d885b14ca000c242882915ea0b545548261155614c44eb89ef003222344a880b1015e1eb428480370d5600d40438310800b2ab4555862b154a377462083911a2a02644ad8c55009e22a4138872b000a2a8433a8cd9048619442f0861b1c56331427e862d009234b429887a502a613940018361022e281403c86670122122c43c828b1cc2037c57e8a0f1aaa15340ef8e3f013a1c043148895070e26ec1c2836f02ea008a002cab115562ab4002801d154a294c4148aad1552000c246835d171e066455589eb13aa27b408e8925103613e4585803910fa007c47a85170d162ddc004821c807313e4556881b124a2aac54483a90a2e1a2c5bb80090475007e554800304b2014a004c20507be04540f1856705dd00165548003003a2ab4555848b154a20a4558819906ba2e3c02a8005198e073404880df00110016552801d15562ab45588003091638fc7308aa904b20d745c78eb318820e4468a809912b6315402788a904e2377439584e5105233643158e2b118634b40a0813f000a186c3168b39112a29a41b78741003e21f40298aad1bba1394554800304b2256c62a8aab0c5638ac6208ea1107603b42a580dd00ea3b1c42b89bb1c8604b41558d550f1a158c017401f803a2aa40018aab155a2ac41ae8eb309ca18ac7158aa51bba310462a895b1186050466c88291a5a001431688950722345404c804f115209c4395861b16723984534836f0e8204fc27c89250332122c52982590a622a2401c868b061e3554155812d1c860f0c4dd80ed0a96037403a8ec707b2215c1c28ea10c520c5400f81de80132ab4004884700c101565558a53155a20a448388770aca229403385e70ca5014e18a837b052900be0e4801a803f08cc0df401d954a007c55087a500062ab4555848b09f2249440d885b14ca09942988a530c3a154c00e8d55004a158c4bb87c103e6198c0c4855902aa0154041401d955a2aac3158d151882256c62a804f118634b44198391013222a466c813f069638ac6ee8aa51052007c6628aa10a5a16f471f889504e21cac30d8049003a2ab441c8a64803b3984534836f09ca000c2458aa901160074031862902ea0e14011caa10f4a2aac2988aad10520d7c272800302da03b42a580dd00ea045c763887d03060f6200fcaad00a6007c4518e60803f2a945568aab10522ac40cc8003091613e44928d55056e007c0488cc6803f2ab4555862b1c7e2aa468a8c4112b6315402788c31a5a20cc6ee8391013222a47158aa51052008c44a82710e56336409f834b0c362ce4534836f0b1a0664272800309160aac00f80630c5205d41c2816d01da152c06e80750bda3b1c1ec8eb3011a00bc2af80da80a72ab42b18052812318745298a050cce015c08f8274810f000c094848b0122021a01ccaa9000609641f382d9007208e43b5409d9bba04b2048c00302a22aa2045cc4118aa0d1c3b6401d9bba0072011c6fb0045021e08e8b81145203c405880af032e082a031ce2b0222390c0314081954a187414987b712da14ac3bb407f80060db41b5848515520134120407d8f96297405a40238b7a0d4c011407994a6241c3338a0500ae1e9408f85650f920302039c36b06da0f5415e406f8906066415082e905d501ae0018a8d13de2aa413083090b421cec05b400380062a92031ce2b010d018611681f30931015643e81c88013214442988470011009e418802080132c8415b821d0d8602a2001c003001229ec286400980122ac200dcaab00aa2dd45558a53004e14c43cc865300ee1fa439e801b0a2e17ac355877f035e094c4c64055804e2aac29887990ca601dc3f4873d0a0e17ac35588cf131900c65558a53079e158c01385310f320e641148a8900621fdc48688d90d46145c1d785a30202042c08a8519098a1eca000c799155614c440d806b154e2aa400084df0de20ebc02a819f014e11f2000c81b154e018c0cd86f315fa2bfc5d183b30002118c077806080c72a9c02a8247014e0ecc031405588e62aa44b0805480d7040403b8a9315ca099442f811502761bda031c81b154e2aac29887991552) (ReplayFast.packedGroup 6 0x6440044003954e008c5588aa100062aac556887703320034051831900172a843338a050c3a294c060800b173d000e017800311ee0732001c0a315520c6c12b8ab1057e0c2c198832d0ad206640068aad0cce257c30e8169003a28140e68a7514f629c43fc802d14c62b0c001820503c215b40f8803d071d00be33385a4805b011c389864305e500a648e8028805707ac0ae40298aca0fd2011caad15622bd40068aa102f62a84558802b15562ab440d800d0cce028c01682651072147c2cb8303059a1474014802d10720994051851f06061474556881b001a2a843338a59005e034c56484f10a4e216c011886d140e0b72017c02b005a00bc41c82650146147c181851d1562165c166883d001a2a845538aab155a0ebc1a682a314b62964531881b0cce13e417283a90a8203e442d8587047616bc2d486c7044a074c4378a1f08a2087c25f40298d32227c1d788cd1196233c014846709e2149c50382dc805f00b441c82650146147c181851d156200ac5558aad1036275c014883904ca028c28f83030b2e0b2c164812f0a3a0b34556800d069a20dc41e849509f215042c24029875e2334014402d955a2992015cab1155a028c5708a64805313c4011885a804f06641de402595560ebc47883b505ee14bc4a34023819e023a005c00b10e50086135819903da122c051811d03ce080c0fb82bf122e0cb400e82ea803f2ab433187c1173e294c30e848b075e007c166834d0a7608ec4e9401f955a20fc43b8319116208ec53183a70871007617e8ab0803317bc020401794f615ec3eb80190de612bc279801715dd006e550803b03da1f0433d814f0c8e148c5b8839d04761b3c19040198af629ec3eb80971082116a00bc68715c5004e0cc88e1007607b41928b7f00e20a0c26180be80230c9450e80851059003e33387c70c7e298420a805b000a2e7c54183c5142a075c0da400b840a15b2004caf305b5001e53088770f8e247404a86ec800b199c08f4003955a2474203853b0962102c46a816f11b611c424986bb0c762452000c00309162ac45528aad105206640028001094a000a002c005000e2aa41258000800b0014005800300120d942b28aad0c7e1f1c365400b800a2a9c004800307aa15940cc836d06d60d940038001154a2aa40078aa9000e00041258aa700162aa40008323000600241b28aad171e00141ea856503320db40038259123a010c3bf823b15ee204c320863b0e0a0044556800900060d945618a5914b6001448e8aa5110a20c42a085eb0bd22634495806880230fbc170823d0cfa13cc0668509072a1e041fb82a9054e112419f89710056151c22a400f95421e9430e8a050852250c00780a500e600b423b8a4506a1003e550861d0cce281402b8aad123a010c008877f16da0afc009400b8006002455680050aca06641b6836b00162aa4003824b0001002e385898b07bd00265548001000e092c002800f155a2a94004800a80232ab40218aad15860dd2007c005001e00045538199058e2aa40038aa50aca00241258839155a246402188610089003e0008285154d00263d5837e800f2ab400284f9164500165528aad10522aa40008003000e0afc130830d0626290c0028aad030a00945c480b1015e142457c8567154a0024001850916b2147455687b700860dd2004c2bf1552000c13083e7023a0ff40374007954a000455483130006098415f8af90a3a06142b38b89000e2a9c14d80050f4a02c40578509140a2ab440d80810a362de4536844305620cd4070822b074a097a003c0011552000c0c28b89154a001405880af0a12066416382bf16b21874189826115f214742b38a050f6e25b44d481690a2e001a002c0011552000c0c280b1015e14241898261057e2be45568025154a2a841f3811d072e02f400483fd061a0012004c00300022aa40c28aa104c20c4c15f8af90a3a159c5c48aa5155a206c0048aad00022aa4001818517120c4c13082bf15f202c405785090a3a159c0cc82c702d21fbc0778517000d0026553806b053610240ea8acd0e3601f407089a513461cdc158833d11aa12ea003caad004e2992002c06f105100065588aad00022a9c5308aab103619e2000c0050022000c0948485154a2aac2988aad155206640008259031a04340038aab021a000c0948aa9090a063455684d300fe158c00d40079542039c3d28891050e15fc43b807701a900060018011025200142428291000200245558aa50f4a14c4556836102a602ec57e4001800600440948485000a005c55280090f4a2aac00180110252121400282910a622aa41308563009a081c0cc8605028a003c1db859b0d1a02b40e480c9155a206c20480070802147442c801d009600640008032802f2aac5568755052100260018011025212140028009155a2aac3aa829080132aac5528531000612140088aa100122aa41308005015a04a41488563003a081c0cc860503de102400381fb00be2ab440d8019003e058c28e885901d220f400b401f80062ab440d801f06b600cc49289d710b1007e550819900061214555853115520e5c25983ff08ba0e8a00ccaad103621f443d892510b200641d9401d955a206c03b8405006d00465528011155a007455087a50cce2aac002810d015a000c2428aa904b20ccc1cf829c803b0044554800306ba0014555810d04b2))) (q (ReplayFast.packedGroup 5 0x164a005c00d1562001c15f8aab155a002433d847714a6002c0d688d90fee0f42005c31b000a095c051800d000600245588007059a0afc55582c9059628740f689c1155a0f3c23b8a5300160c0c28e803b0a62003c33d80130636001412b80a3001a000c0048ab1000e0b3415f8aab05920b2c50e8aad079e11dc529800b0606147401d853103320f9c00f838d11a2006a009c013019e2e7c385801b0f1e2b0404940139556294c55688b1075e2db41c683a915821aaa008c15909f61b22005c67b063207e41a8801a800f00140518007107e0c6c554400780062ac400881f5001200140f680a3001a2aa41d6831b0076095c1f9830b0f9a2ab41968331055220a457a87ed08ba002c0f4811d143a005c036800701c6062c0a6401180120044555867b000a000c55480ff08ee294c01d840f03f214c455686c110ee222c2bd83cf04720e34114892711b20ebc08481188023004400480a3000a2ac44df8371154d004600480a3000a2ac44df867b00062aa401d825703f2279c15480210111003e3e0800980122ab4414400980062ac4004800503da028c0cc895d0b921fe457f800b83ea2aa418d803b04ae1b643e64009801220a4556400980162ab4558800303da028c0cc88e1023612844ae81e10b92081400780a31562000c55680090009003e051800d156206643ff8a53000a000c554831b0076095c3e8853f0a6221dc008888b15f607e44ff8b8f071a003c1d7892d020900460518aa90636001412b8003007614c429f8ab103321ffc52980270ea201b40088aa9049a0e4c2c5827b04722b0440f401180ba21dc529800f005223ec477889b0769003e43b8a5314ea23c447e8a71004a0b0434984ed119e0064404400b800600145588aad10522aac0518009937e07b425b8aa900260054008400795520c6c01d825716d100165588007057e2aac556800d000a299441b883d00c9001e0518597155a2992002caad10522ac400180a30332046c4ae83b70b2e2ab45324003800600340028aa080072ab40018a6100460034550866701462aa418d825700122aac558800b155a2a84011800300122aac0068667000d002e41f8303059a14743e3807b09ce2272004c00d014600240078aac801326fc5584003954e2ac40cc800d0046028c554831b04ae000c4df8b4306062aac166851d00122ab405180231562000c4df8aab15520034553825716860b3418d83030a3a06645b683a900150026273800a800720e4554802304ae0c6c5538ab11542199c0518003137e2d0c54c825b06062aac16682cb059214742d28199155a003433380a3025e12540158b9f11622db41d4814306b6) (q (ReplayFast.packedGroup 1 0x1c004800303da0b241658a1d014606640f382030056003c006867b000a2aa418d803b04ae002c0fa87cd07e624fc360875b06c628cc1b9809b0022) (ReplayFast.packedGroup 0 0x154a000400184871561000e55688291562))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x448a40000900000008000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x448a40000900000008000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x448a40000900000008000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 175, 204, 207, 226, 229, 231, 235, 238, 242] 0x448a40000900000008000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
